import Nonject.Fmt.Build
import Nonject.Fmt.Literal

/-!
# Building blocks: SQL (PostgreSQL, MySQL and SQLite)

The lexer of a SQL query as the database reads it, per dialect:

* `postgres`: PostgreSQL with `standard_conforming_strings = on` (the default since
  9.1). In `'...'` a backslash is an ordinary character and a quote is escaped by
  doubling it. `"..."` is a quoted identifier. Block comments nest.
* `mysql`: MySQL with the default `sql_mode` (no `NO_BACKSLASH_ESCAPES`, no
  `ANSI_QUOTES`). In `'...'` and `"..."` a backslash starts an escape sequence and a
  doubled quote also stands for one quote. `` `...` `` is a quoted identifier.
* `sqlite`: SQLite. In `'...'` a backslash is an ordinary character and a quote is
  escaped by doubling it. `"..."` and `` `...` `` (a quote doubled) and `[...]` (up to the
  first `]`, no escape) are quoted identifiers. Block comments do not nest. A byte order
  mark between tokens is a blank.

Tokens: `word` (identifiers and keywords, which the lexer does not tell apart),
`ident` (quoted identifiers), `str` (string literals, decoded), `num`, `param` (`$1`,
`?`), `op` (one character each; whitespace is dropped) and `comment`.

## Numbers with a sign

A `-` right before a digit belongs to the number (`num` with content `-5`) where only an
operand can follow: after `=`, `<`, `>`, `+`, `*`, `/`, `(`, `[` and `,`, and after `- `
with a blank. So `"... WHERE id = " + n` has the same tokens for every integer `n`.
Anywhere else `-` is an operator token: after an operand (`5 -5`), after a word (the
lexer does not tell the keyword of `LIMIT -5` from the column of `price -5`), after
MySQL's `@`, and
directly after an operator with one of `~!@#%^&|?`, which PostgreSQL reads as one
operator with the `-` (`|-`, `!=-`; with a blank after it, `!= -5`, it is a sign).
PostgreSQL's `::` binds tighter than the sign (`-5::int` is `-(5::int)`): a cast after a
number with a sign is an error, and one after a number and a comment, sign or not.

`word` is code: a value may not be part of one (`Desc.code`). Values go into string
literals, quoted identifiers and numbers.

## Fail closed

Errors, never guesses: prefixed string literals (`E'...'`, `X'...'`, `_utf8'...'`: an
identifier directly followed by a quote); PostgreSQL dollar quoting; MySQL executable
comments and optimizer hints (`/*!`, `/*+`); MySQL `--` at the end of the input; a
number directly followed by an identifier character (`1abc`, `0x1F`); control
characters outside strings and comments; NUL anywhere in PostgreSQL and in MySQL
comments; SQLite: `$name`, `#`, `^`, `{`, `}`, `]`, numbers with `_`, NUL, and a block comment
without an end (SQLite reads it up to the end of the query).

PostgreSQL block comments nest to any depth: each `/*` inside a comment pushes on the
block's stack, each `*/` pops, and the comment ends at the `*/` that finds the stack
empty.

## Simplifications

They do not change which characters belong to which token: operators are
one-character tokens (`<=` is `<`, `=`), PostgreSQL's concatenation of string
literals separated by a newline is not modelled (they stay two tokens). SQLite reads
`"x"` as a string if no column has that name; here it is always an `ident`. Its named
parameters `:x` and `@x` are an operator and a word.

## Compared with

The version 1 SQL model (`NonjectTest/Reference/Sql/`) on many texts, and through it
with PostgreSQL and MySQL; all three dialects directly with the databases
(`scripts/test-databases.sh`; SQLite as Python's `sqlite3` runs it).
-/

namespace Nonject.Fmt.Blocks.Sql

open Nonject.Fmt.Desc

inductive Dialect where
  | postgres
  | mysql
  | sqlite
  deriving DecidableEq, Repr, Hashable

inductive Phase where
  | int | frac | expStart | expSign | expDigits
  deriving DecidableEq, Repr, Hashable

/-- What precedes a gap between tokens: whether a `-` there can be the sign of a number. -/
inductive Gap where
  /-- An operand, a word, or the start of the query: `-` is an operator. -/
  | operand
  /-- An operator, `(`, `[` or `,`: a `-` right before a digit is the number's sign. -/
  | unary
  /-- Directly after an operator with one of `~!@#%^&|?`: PostgreSQL reads a `-` that
  follows without a blank as part of the operator (`|-`, `!=-`). -/
  | glued
  /-- PostgreSQL: after a number and a comment, or at the `-` or `/` that may start one.
  A cast here could belong to a number with a sign, so it is an error. -/
  | number
  deriving DecidableEq, Repr, Hashable

inductive St where
  | start (g : Gap)
  | word
  | num (p : Phase) (signed : Bool)
  /-- PostgreSQL: blanks after a number, which decide whether a cast follows it. -/
  | numBlank (signed : Bool)
  | dot
  | str (q : Char)
  | strQuote (q : Char)
  | strEsc (q : Char)
  | qid (q : Char)
  | qidQuote (q : Char)
  /-- SQLite: `[...]`. -/
  | bracket
  | bracketEnd
  | dash (g : Gap)
  | dashDash (g : Gap)
  | slash (g : Gap)
  | slashStar (g : Gap)
  | lineComment (g : Gap)
  | blockFirst (g : Gap)
  | block (g : Gap)
  | blockStar (g : Gap)
  | blockSlash (g : Gap)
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

/-- The gaps of a dialect: only PostgreSQL has a cast (`::`), which binds tighter than a
sign. -/
def gaps (d : Dialect) : List Gap :=
  [.operand, .unary, .glued] ++ (if d = .postgres then [.number] else [])

/-- The gap after a blank. -/
def Gap.blank : Gap → Gap
  | .glued => .unary
  | g => g

/-- The gap after the operator character `c`. In MySQL `@` is a user variable with an
empty name if no name follows: an operand. SQLite has no operator `@`. -/
def Gap.afterOp (d : Dialect) (g : Gap) (c : Char) : Gap :=
  if "([,".toList.contains c then .unary
  else if d ≠ .postgres ∧ c = '@' then .operand
  else if "~!@#%^&|?".toList.contains c then .glued
  else if "+*<>=/".toList.contains c then (if g = .glued then .glued else .unary)
  else .operand

def all (d : Dialect) : List St :=
  let quotes := if d = .mysql then ['\'', '"'] else ['\'']
  let qids := match d with
    | .postgres => ['"']
    | .mysql => ['`']
    | .sqlite => ['"', '`']
  let signs := if d = .postgres then [false, true] else [false]
  (gaps d).map .start ++ [.word] ++ signs.flatMap (fun s => phases.map (.num · s)) ++
  (if d = .postgres then [.numBlank false, .numBlank true] else []) ++ [.dot] ++
  quotes.flatMap (fun q => [.str q, .strQuote q] ++ (if d = .mysql then [.strEsc q] else [])) ++
  qids.flatMap (fun q => [.qid q, .qidQuote q]) ++
  (if d = .sqlite then [.bracket, .bracketEnd] else []) ++
  (gaps d).flatMap (fun g =>
    [.dash g, .slash g, .slashStar g, .lineComment g] ++
    (if d = .mysql then [.dashDash g, .blockFirst g] else []) ++
    [.block g, .blockStar g] ++ (if d = .postgres then [.blockSlash g] else [])) ++
  (if d = .postgres then [.dollar] else []) ++ (if d = .mysql then [] else [.param])

/-- NUL: an error everywhere in PostgreSQL and SQLite. -/
def pgNul (d : Dialect) : List (List Char × SAct St) :=
  if d ≠ .mysql then [(['\x00'], .fail "NUL")] else []

/-- The rules after a number's digits: an identifier character is an error, any other
ASCII character ends the number. In PostgreSQL the token goes on over blanks, which are
dropped: whether a cast follows is decided inside the token, so that a number with a sign
(`signed`) and one without leave the lexer in the same state. -/
def numEnd (d : Dialect) (signed : Bool) : List (List Char × SAct St) :=
  (identContAscii, .fail "number followed by an identifier character") ::
  (if d = .postgres then
    [(whitespace, .drop (.numBlank signed)),
     ([':'], if signed then .fail "a cast after a number with a sign"
       else .close (.start .operand)),
     (['-', '/'], .close (.start .number))]
  else []) ++ [(nonIdentAscii, .close (.start .operand))]

def mysqlEscapes : List (List Char × SAct St) :=
  [(['0'], .go [] (.lit ['\x00']) (.str '?')), (['b'], .go [] (.lit ['\x08']) (.str '?')),
   (['n'], .go [] (.lit ['\n']) (.str '?')), (['r'], .go [] (.lit ['\r']) (.str '?')),
   (['t'], .go [] (.lit ['\t']) (.str '?')), (['Z'], .go [] (.lit ['\x1a']) (.str '?')),
   (['%', '_'], .go [] (.prefixed ['\\']) (.str '?'))]

def retarget (q : Char) : SAct St → SAct St
  | .go t o (.str _) => .go t o (.str q)
  | a => a

def state (d : Dialect) : St → SState St
  | .start g =>
    { name := "between tokens", kind := some "token"
      rules := pgNul d ++
        [(whitespace, .drop (.start g.blank)), (['\''], .drop (.str '\'')),
         (['"'], if d = .mysql then .drop (.str '"') else .drop (.qid '"')),
         (['`'], if d = .postgres then .fail "backquote" else .drop (.qid '`')),
         (identStartAscii, .keep .word), (digitChars, .keep (.num .int false)),
         (['.'], .keep .dot), (['-'], .keep (.dash g)), (['/'], .keep (.slash g)),
         (['$'], if d = .postgres then .keep .dollar else .fail "identifier starting with $"),
         (['#'], match d with
           | .postgres => .go [op '#'] .drop (.start (g.afterOp d '#'))
           | .mysql => .drop (.lineComment g)
           | .sqlite => .fail "#"),
         (['?'], match d with
           | .postgres => .go [op '?'] .drop (.start (g.afterOp d '?'))
           | .mysql => .go [⟨"param", ['?']⟩] .drop (.start .operand)
           | .sqlite => .keep .param)] ++
        (if d = .sqlite then
          [(['['], .drop .bracket), (['^', '{', '}', ']'], .fail "not a token in SQLite"),
           -- A byte order mark is a blank.
           (['\ufeff'], .drop (.start g.blank))]
        else []) ++
        (if g = .number then [([':'], .fail "a cast after a number and a comment")] else []) ++
        opChars.map (fun c => ([c], .go [op c] .drop (.start (g.afterOp d c)))) ++
        [(ascii, .fail "unexpected character")]
      dflt := .keep .word
      atEnd := .drop [] }
  | .word =>
    { name := "in a word", kind := some "word"
      rules := pgNul d ++ [(identContAscii, .keep .word),
        (['\'', '"', '`'], .fail "prefixed literal"), (nonIdentAscii, .close (.start .operand))]
      dflt := .keep .word }
  | .num .int s =>
    { name := "in a number", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .int s)), (['.'], .keep (.num .frac s)),
        (['e', 'E'], .keep (.num .expStart s))] ++ numEnd d s
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .num .frac s =>
    { name := "in a number, after the point", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .frac s)),
        (['e', 'E'], .keep (.num .expStart s))] ++ numEnd d s
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .num .expStart s =>
    { name := "after the exponent's e", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits s)),
        (['+', '-'], .keep (.num .expSign s))]
      dflt := .fail "malformed exponent", atEnd := .fail "malformed exponent", hole := false }
  | .num .expSign s =>
    { name := "after the exponent's sign", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits s))]
      dflt := .fail "malformed exponent", atEnd := .fail "malformed exponent", hole := false }
  | .num .expDigits s =>
    { name := "in the exponent", kind := some "num"
      rules := pgNul d ++ [(digitChars, .keep (.num .expDigits s))] ++ numEnd d s
      dflt := .fail "number followed by an identifier character"
      hole := false }
  | .numBlank s =>
    { name := "after a number and a blank", kind := some "num"
      rules := pgNul d ++ (numEnd d s).drop 1
      dflt := .close (.start .operand), hole := false }
  | .dot =>
    { name := "after .", kind := some "op"
      rules := pgNul d ++ [(digitChars, .keep (.num .frac false))]
      dflt := .close (.start .operand), hole := false }
  | .str q =>
    { name := s!"in a string {q}...{q}", kind := some "str"
      rules := pgNul d ++ [([q], .drop (.strQuote q))] ++
        (if d = .mysql then [(['\\'], .drop (.strEsc q))] else [])
      dflt := .keep (.str q)
      atEnd := .fail "unterminated string" }
  | .strQuote q =>
    { name := s!"after {q} in a string", kind := some "str"
      rules := pgNul d ++ [([q], .keep (.str q))]
      dflt := .close (.start .operand), hole := false }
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
      dflt := .close (.start .operand), hole := false }
  | .bracket =>
    { name := "in a quoted identifier [...]", kind := some "ident"
      rules := pgNul d ++ [([']'], .go [] .drop .bracketEnd)]
      dflt := .keep .bracket
      atEnd := .fail "unterminated quoted identifier" }
  | .bracketEnd =>
    { name := "after ]", kind := some "ident"
      rules := pgNul d
      dflt := .close (.start .operand), hole := false }
  | .dash g =>
    -- A sign where an operand must follow, right before a digit: part of the number.
    -- After `- ` an operand must follow in any case.
    { name := "after -", kind := some "op"
      rules := pgNul d ++
        [(['-'], if d = .mysql then .keep (.dashDash g) else .emit none [] (.lineComment g))] ++
        (if g = .unary then [(digitChars, .keep (.num .int (d = .postgres)))] else []) ++
        [(whitespace, .close (.start .unary))]
      dflt := .close (.start (if g = .glued then .glued else .operand)), hole := false }
  | .dashDash g =>
    -- MySQL: `--` starts a comment only if a blank or a control character follows.
    { name := "after --"
      rules := [(['\n'], .emit none [comment] (.start g)), (['\x00'], .fail "NUL"),
        (' ' :: (List.range 32).map Char.ofNat, .emit none [] (.lineComment g))]
      dflt := .emit none [op '-', op '-'] (.start .operand)
      atEnd := .fail "-- at the end of the input", hole := false }
  | .slash g =>
    { name := "after /", kind := some "op"
      rules := pgNul d ++ [(['*'], .emit none [] (.slashStar g))]
      dflt := .close (.start (g.afterOp d '/')), hole := false }
  | .slashStar g =>
    { name := "after /*"
      rules := [(['*'], .drop (if d = .mysql then .blockFirst g else .block g))]
      dflt := .fail "internal", atEnd := .fail "internal", hole := false }
  | .lineComment g =>
    { name := "in a line comment"
      rules := [(['\x00'], .fail "NUL"),
        ((if d = .postgres then ['\n', '\r'] else ['\n']), .go [comment] .drop (.start g))]
      dflt := .drop (.lineComment g)
      atEnd := .drop [comment], hole := false }
  | .blockFirst g =>
    { name := "after /* (MySQL)"
      rules := [(['\x00'], .fail "NUL"),
        (['!', '+'], .fail "executable comment or optimizer hint"),
        (['*'], .drop (.blockStar g))]
      dflt := .drop (.block g)
      atEnd := .fail "unterminated comment", hole := false }
  | .block g =>
    { name := "in a block comment"
      rules := [(['\x00'], .fail "NUL"), (['*'], .drop (.blockStar g))] ++
        (if d = .postgres then [(['/'], .drop (.blockSlash g))] else [])
      dflt := .drop (.block g)
      atEnd := .fail "unterminated comment", hole := false }
  | .blockStar g =>
    { name := "after * in a block comment"
      rules := [(['\x00'], .fail "NUL"),
        -- PostgreSQL: the end of a nested comment pops; with an empty stack the
        -- outermost comment ends.
        (['/'], if d = .postgres then .pop [] .drop (.go [comment] .drop (.start g))
          else .go [comment] .drop (.start g)),
        (['*'], .drop (.blockStar g))]
      dflt := .drop (.block g)
      atEnd := .fail "unterminated comment", hole := false }
  | .blockSlash g =>
    { name := "after / in a block comment"
      rules := [(['\x00'], .fail "NUL"), (['*'], .push [] .drop (.block g) (.block g)),
        (['/'], .drop (.blockSlash g))]
      dflt := .drop (.block g)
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
        (nonIdentAscii, .close (.start .operand))]
      dflt := .fail "parameter followed by an identifier character"
      hole := false }

def lexer (d : Dialect) : Desc :=
  { build (match d with | .postgres => "PostgreSQL" | .mysql => "MySQL" | .sqlite => "SQLite") (all d) (.start .operand) (state d) with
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

/-- `sqlite`, with the state table still to be built. -/
def sqliteBuilt : Desc := lexer .sqlite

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

set_option maxRecDepth 100000 in
/-- SQLite; the state table as a literal (`Fmt.Literal`). -/
@[implemented_by sqliteBuilt]
def sqlite : Desc :=
  { sqliteBuilt with states := states_of% sqliteBuilt, init := init_of% sqliteBuilt }

end Nonject.Fmt.Blocks.Sql
