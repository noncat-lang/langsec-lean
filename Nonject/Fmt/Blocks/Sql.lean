import Nonject.Fmt.Build
import Nonject.Fmt.Literal

/-!
# Building blocks: SQL (PostgreSQL and MySQL)

The lexer of a SQL query as the database reads it, per dialect:

* `postgres`: PostgreSQL with `standard_conforming_strings = on` (the default since
  9.1). In `'...'` a backslash is an ordinary character and a quote is escaped by
  doubling it. `"..."` is a quoted identifier. Block comments nest.
* `mysql`: MySQL with the default `sql_mode` (no `NO_BACKSLASH_ESCAPES`, no
  `ANSI_QUOTES`). In `'...'` and `"..."` a backslash starts an escape sequence and a
  doubled quote also stands for one quote. `` `...` `` is a quoted identifier.

Tokens: `word` (identifiers and keywords, which the lexer does not tell apart),
`ident` (quoted identifiers), `str` (string literals, decoded), `num`, `param` (`$1`,
`?`), `op` (one character each; whitespace is dropped) and `comment`.

`word` is code: a value may not be part of one (`Desc.code`). Values go into string
literals, quoted identifiers and numbers.

## Fail closed

Errors, never guesses: prefixed string literals (`E'...'`, `X'...'`, `_utf8'...'`: an
identifier directly followed by a quote); PostgreSQL dollar quoting; MySQL executable
comments and optimizer hints (`/*!`, `/*+`); MySQL `--` at the end of the input; a
number directly followed by an identifier character (`1abc`, `0x1F`); control
characters outside strings and comments; NUL anywhere in PostgreSQL and in MySQL
comments.

PostgreSQL block comments nest to any depth: each `/*` inside a comment pushes on the
block's stack, each `*/` pops, and the comment ends at the `*/` that finds the stack
empty.

## Simplifications

They do not change which characters belong to which token: operators are
one-character tokens (`<=` is `<`, `=`), PostgreSQL's concatenation of string
literals separated by a newline is not modelled (they stay two tokens).

## Compared with

The version 1 SQL model (`NonjectTest/Reference/Sql/`) on many texts, and through it
with PostgreSQL and MySQL (`scripts/test-databases.sh`).
-/

namespace Nonject.Fmt.Blocks.Sql

open Nonject.Fmt.Desc

inductive Dialect where
  | postgres
  | mysql
  deriving DecidableEq, Repr, Hashable

inductive Phase where
  | int | frac | expStart | expSign | expDigits
  deriving DecidableEq, Repr, Hashable

inductive St where
  | start
  | word
  | num (p : Phase)
  | dot
  | str (q : Char)
  | strQuote (q : Char)
  | strEsc (q : Char)
  | qid (q : Char)
  | qidQuote (q : Char)
  | dash
  | dashDash
  | slash
  | slashStar
  | lineComment
  | blockFirst
  | block
  | blockStar
  | blockSlash
  | dollar
  | param
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def whitespace : List Char := [' ', '\t', '\n', '\r', '\x0c']
def identStartAscii : List Char := asciiLetters ++ ['_']
def identContAscii : List Char := identStartAscii ++ digitChars ++ ['$']
/-- ASCII characters that cannot continue an identifier. -/
def nonIdentAscii : List Char := ascii.filter fun c => !identContAscii.contains c
def opChars : List Char := "(),;+*<>=!|&^%~@:[]{}".toList

def op (c : Char) : Tok := ⟨"op", [c]⟩
def comment : Tok := ⟨"comment", []⟩

def phases : List Phase := [.int, .frac, .expStart, .expSign, .expDigits]

def all (d : Dialect) : List St :=
  let quotes := if d = .postgres then ['\''] else ['\'', '"']
  let qids := if d = .postgres then ['"'] else ['`']
  [.start, .word] ++ phases.map .num ++ [.dot] ++
  quotes.flatMap (fun q => [.str q, .strQuote q] ++ (if d = .mysql then [.strEsc q] else [])) ++
  qids.flatMap (fun q => [.qid q, .qidQuote q]) ++
  [.dash, .slash, .slashStar, .lineComment] ++
  (if d = .mysql then [.dashDash, .blockFirst] else [.dollar, .param]) ++
  [.block, .blockStar] ++ (if d = .postgres then [.blockSlash] else [])

/-- NUL: an error everywhere in PostgreSQL. -/
def pgNul (d : Dialect) : List (List Char × SAct St) :=
  if d = .postgres then [(['\x00'], .fail "NUL")] else []

/-- The rules after a number's digits: an identifier character is an error, any other
ASCII character ends the number. -/
def numEnd : List (List Char × SAct St) :=
  [(identContAscii, .fail "number followed by an identifier character"),
   (nonIdentAscii, .close .start)]

def mysqlEscapes : List (List Char × SAct St) :=
  [(['0'], .go [] (.lit ['\x00']) (.str '?')), (['b'], .go [] (.lit ['\x08']) (.str '?')),
   (['n'], .go [] (.lit ['\n']) (.str '?')), (['r'], .go [] (.lit ['\r']) (.str '?')),
   (['t'], .go [] (.lit ['\t']) (.str '?')), (['Z'], .go [] (.lit ['\x1a']) (.str '?')),
   (['%', '_'], .go [] (.prefixed ['\\']) (.str '?'))]

def retarget (q : Char) : SAct St → SAct St
  | .go t o (.str _) => .go t o (.str q)
  | a => a

def state (d : Dialect) : St → SState St
  | .start =>
    { name := "between tokens", kind := some "token"
      rules := pgNul d ++
        [(whitespace, .drop .start), (['\''], .drop (.str '\'')),
         (['"'], if d = .postgres then .drop (.qid '"') else .drop (.str '"')),
         (['`'], if d = .postgres then .fail "backquote" else .drop (.qid '`')),
         (identStartAscii, .keep .word), (digitChars, .keep (.num .int)),
         (['.'], .keep .dot), (['-'], .keep .dash), (['/'], .keep .slash),
         (['$'], if d = .postgres then .keep .dollar else .fail "identifier starting with $"),
         (['#'], if d = .postgres then .go [op '#'] .drop .start else .drop .lineComment),
         (['?'], if d = .postgres then .go [op '?'] .drop .start
           else .go [⟨"param", ['?']⟩] .drop .start)] ++
        opChars.map (fun c => ([c], .go [op c] .drop .start)) ++
        [(ascii, .fail "unexpected character")]
      dflt := .keep .word
      atEnd := .drop [] }
  | .word =>
    { name := "in a word", kind := some "word"
      rules := pgNul d ++ [(identContAscii, .keep .word),
        (['\'', '"', '`'], .fail "prefixed literal"), (nonIdentAscii, .close .start)]
      dflt := .keep .word }
  | .num .int =>
    { name := "in a number", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .int)), (['.'], .keep (.num .frac)),
        (['e', 'E'], .keep (.num .expStart))] ++ numEnd
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .num .frac =>
    { name := "in a number, after the point", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .frac)),
        (['e', 'E'], .keep (.num .expStart))] ++ numEnd
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .num .expStart =>
    { name := "after the exponent's e", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits)),
        (['+', '-'], .keep (.num .expSign))]
      dflt := .fail "malformed exponent", atEnd := .fail "malformed exponent", hole := false }
  | .num .expSign =>
    { name := "after the exponent's sign", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits))]
      dflt := .fail "malformed exponent", atEnd := .fail "malformed exponent", hole := false }
  | .num .expDigits =>
    { name := "in the exponent", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits))] ++ numEnd
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .dot =>
    { name := "after .", kind := some "op"
      rules := pgNul d ++ [(digitChars, .keep (.num .frac))]
      dflt := .close .start, hole := false }
  | .str q =>
    { name := s!"in a string {q}...{q}", kind := some "str"
      rules := pgNul d ++ [([q], .drop (.strQuote q))] ++
        (if d = .mysql then [(['\\'], .drop (.strEsc q))] else [])
      dflt := .keep (.str q)
      atEnd := .fail "unterminated string" }
  | .strQuote q =>
    { name := s!"after {q} in a string", kind := some "str"
      rules := pgNul d ++ [([q], .keep (.str q))]
      dflt := .close .start, hole := false }
  | .strEsc q =>
    { name := s!"after \\ in a string {q}...{q}", kind := some "str"
      rules := mysqlEscapes.map fun (cs, a) => (cs, retarget q a)
      dflt := .keep (.str q)
      atEnd := .fail "unterminated string", hole := false }
  | .qid q =>
    { name := s!"in a quoted identifier {q}...{q}", kind := some "ident"
      rules := pgNul d ++ [([q], .drop (.qidQuote q))]
      dflt := .keep (.qid q)
      atEnd := .fail "unterminated quoted identifier" }
  | .qidQuote q =>
    { name := s!"after {q} in a quoted identifier", kind := some "ident"
      rules := pgNul d ++ [([q], .keep (.qid q))]
      dflt := .close .start, hole := false }
  | .dash =>
    { name := "after -", kind := some "op"
      rules := pgNul d ++
        [(['-'], if d = .postgres then .emit none [] .lineComment else .keep .dashDash)]
      dflt := .close .start, hole := false }
  | .dashDash =>
    -- MySQL: `--` starts a comment only if a blank or a control character follows.
    { name := "after --"
      rules := [(['\n'], .emit none [comment] .start), (['\x00'], .fail "NUL"),
        (' ' :: (List.range 32).map Char.ofNat, .emit none [] .lineComment)]
      dflt := .emit none [op '-', op '-'] .start
      atEnd := .fail "-- at the end of the input", hole := false }
  | .slash =>
    { name := "after /", kind := some "op"
      rules := pgNul d ++ [(['*'], .emit none [] .slashStar)]
      dflt := .close .start, hole := false }
  | .slashStar =>
    { name := "after /*"
      rules := [(['*'], .drop (if d = .postgres then .block else .blockFirst))]
      dflt := .fail "internal", atEnd := .fail "internal", hole := false }
  | .lineComment =>
    { name := "in a line comment"
      rules := [(['\x00'], .fail "NUL"),
        ((if d = .postgres then ['\n', '\r'] else ['\n']), .go [comment] .drop .start)]
      dflt := .drop .lineComment
      atEnd := .drop [comment], hole := false }
  | .blockFirst =>
    { name := "after /* (MySQL)"
      rules := [(['\x00'], .fail "NUL"),
        (['!', '+'], .fail "executable comment or optimizer hint"),
        (['*'], .drop .blockStar)]
      dflt := .drop .block
      atEnd := .fail "unterminated comment", hole := false }
  | .block =>
    { name := "in a block comment"
      rules := [(['\x00'], .fail "NUL"), (['*'], .drop .blockStar)] ++
        (if d = .postgres then [(['/'], .drop .blockSlash)] else [])
      dflt := .drop .block
      atEnd := .fail "unterminated comment", hole := false }
  | .blockStar =>
    { name := "after * in a block comment"
      rules := [(['\x00'], .fail "NUL"),
        -- PostgreSQL: the end of a nested comment pops; with an empty stack the
        -- outermost comment ends.
        (['/'], if d = .postgres then .pop [] .drop (.go [comment] .drop .start)
          else .go [comment] .drop .start),
        (['*'], .drop .blockStar)]
      dflt := .drop .block
      atEnd := .fail "unterminated comment", hole := false }
  | .blockSlash =>
    { name := "after / in a block comment"
      rules := [(['\x00'], .fail "NUL"), (['*'], .push [] .drop .block .block),
        (['/'], .drop .blockSlash)]
      dflt := .drop .block
      atEnd := .fail "unterminated comment", hole := false }
  | .dollar =>
    { name := "after $", kind := some "param"
      rules := pgNul d ++ [(digitChars, .keep .param)]
      dflt := .fail "dollar-quoted string"
      atEnd := .fail "dollar-quoted string", hole := false }
  | .param =>
    { name := "in a parameter", kind := some "param"
      rules := pgNul d ++ [(digitChars, .keep .param),
        (identContAscii, .fail "parameter followed by an identifier character"),
        (nonIdentAscii, .close .start)]
      dflt := .fail "parameter followed by an identifier character"
      hole := false }

def lexer (d : Dialect) : Desc :=
  { build (if d = .postgres then "PostgreSQL" else "MySQL") (all d) .start (state d) with
    valid := fun c => d = .mysql || c != '\x00'
    attacks := ["x' OR 1=1 -- ", "x\\' OR 1=1 -- ", "1 OR 1=1", "1;DROP TABLE users", "''",
      "\\\\'", "-5", "1e5", "1 ", "a"]
    sample := "a"
    markers := ["comment", "op", "word"]
    code := ["word"] }

/-- `postgres`, with the state table still to be built. -/
def postgresBuilt : Desc := lexer .postgres

/-- `mysql`, with the state table still to be built. -/
def mysqlBuilt : Desc := lexer .mysql

set_option maxRecDepth 100000 in
/-- PostgreSQL (`standard_conforming_strings = on`); the state table as a literal (`Fmt.Literal`). -/
@[implemented_by postgresBuilt]
def postgres : Desc :=
  { postgresBuilt with states := states_of% postgresBuilt, init := init_of% postgresBuilt }

set_option maxRecDepth 100000 in
/-- MySQL (default `sql_mode`); the state table as a literal (`Fmt.Literal`). -/
@[implemented_by mysqlBuilt]
def mysql : Desc :=
  { mysqlBuilt with states := states_of% mysqlBuilt, init := init_of% mysqlBuilt }

end Nonject.Fmt.Blocks.Sql
