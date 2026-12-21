/-!
# SQL lexer model

A token-level model of SQL, parameterised by dialect (see `docs/design.md`, §3).

## Dialects

* `Dialect.postgres`: PostgreSQL with `standard_conforming_strings = on` (the
  default since 9.1). In `'...'` a backslash is an ordinary character and a quote
  is escaped by doubling it. `"..."` is a quoted identifier.
* `Dialect.mysql`: MySQL with default `sql_mode` (no `NO_BACKSLASH_ESCAPES`, no
  `ANSI_QUOTES`). In `'...'` and `"..."` a backslash starts an escape sequence and
  a doubled quote also stands for one quote. `` `...` `` is a quoted identifier.

## Fail closed

The model does not cover all of SQL. Wherever the real lexer does something the
model does not describe, the model returns an error instead of guessing. A query
the model cannot lex is "not checkable", never "safe". Rejected on purpose:

* prefixed string literals (`E'...'`, `X'...'`, `N'...'`, `_utf8'...'`, ...):
  an identifier directly followed by a quote character;
* PostgreSQL dollar quoting (`$$...$$`, `$tag$...$tag$`);
* MySQL executable comments and optimizer hints (`/*! ... */`, `/*+ ... */`);
* MySQL `--` at the very end of the input;
* a number directly followed by an identifier character (`1abc`, `0x1F`);
* control characters outside strings and comments, NUL anywhere in PostgreSQL,
  and NUL in MySQL comments (MySQL's parser stops there).

## Simplifications

These do not change which characters belong to which token, so they do not
affect confinement:

* operators are single-character tokens (`<=` lexes as `<`, `=`);
* whitespace is dropped;
* PostgreSQL's concatenation of string literals separated by a newline is not
  modelled: they stay separate tokens;
* keywords are not distinguished from identifiers.

## Structure

The lexer is a state machine that reads one character per step (`step`) and returns
the tokens it emits.
`run` folds `step` over a list of characters, and `run_append` states that
lexing `a ++ b` is lexing `a`, then continuing with `b`. That is the shape the
confinement proofs for query templates will use.
-/

namespace LangSec.Sql

/-- The SQL dialects covered by v1. -/
inductive Dialect where
  | postgres
  | mysql
  deriving Repr, DecidableEq

/-- A SQL token. Contents are decoded: escapes are already resolved. -/
inductive Token where
  /-- An identifier or keyword. -/
  | word (s : List Char)
  /-- A quoted identifier (`"..."` in PostgreSQL, `` `...` `` in MySQL), decoded. -/
  | quotedIdent (s : List Char)
  /-- A string literal, decoded. -/
  | str (s : List Char)
  /-- A number literal, as written. -/
  | num (s : List Char)
  /-- A bind parameter: `$1` in PostgreSQL, `?` in MySQL. -/
  | param (s : List Char)
  /-- A single operator or punctuation character. -/
  | op (c : Char)
  /-- A comment. Its text is irrelevant for the structure. -/
  | comment
  deriving Repr, DecidableEq, BEq

/-- Why the model rejects an input. -/
inductive LexError where
  | unterminatedString
  | unterminatedQuotedIdent
  | unterminatedComment
  /-- The input uses a construct the model does not cover (see the module doc). -/
  | unsupported (what : String)
  | unexpectedChar (c : Char)
  deriving Repr, DecidableEq, BEq

/-- Where the lexer is inside a number literal. -/
inductive NumPhase where
  /-- In the integer digits. -/
  | int
  /-- After the decimal point. -/
  | frac
  /-- Right after `e` / `E`. -/
  | expStart
  /-- Right after `e+` / `e-`. -/
  | expSign
  /-- In the exponent digits. -/
  | expDigits
  deriving Repr, DecidableEq, BEq

/-- The lexer mode. Accumulators hold the characters read so far, in reverse order. -/
inductive Mode where
  | start
  | word (acc : List Char)
  | num (phase : NumPhase) (acc : List Char)
  /-- Just read `.`: a number (`.5`) or the operator `.`. -/
  | dot
  /-- Inside a string literal delimited by `q`. -/
  | str (q : Char) (acc : List Char)
  /-- Inside a string literal, just read `q`: the end, or the first half of `qq`. -/
  | strQuote (q : Char) (acc : List Char)
  /-- Inside a string literal, just read a backslash (MySQL only). -/
  | strEsc (q : Char) (acc : List Char)
  | quotedIdent (q : Char) (acc : List Char)
  | quotedIdentQuote (q : Char) (acc : List Char)
  /-- Just read `-`: the operator, or the start of `--`. -/
  | dash
  /-- Just read `--` (MySQL only, which needs whitespace after it for a comment). -/
  | dashDash
  /-- Just read `/`: the operator, or the start of `/*`. -/
  | slash
  | lineComment
  /-- Just read `/*` (MySQL only, to reject `/*!` and `/*+`). -/
  | blockFirst
  /-- Inside a block comment, nested `depth` deep (PostgreSQL nests, MySQL does not). -/
  | block (depth : Nat)
  /-- Inside a block comment, just read `*`. -/
  | blockStar (depth : Nat)
  /-- Inside a block comment, just read `/` (PostgreSQL only, for nesting). -/
  | blockSlash (depth : Nat)
  /-- Just read `$` (PostgreSQL only). -/
  | dollar
  /-- In a PostgreSQL parameter `$n`. -/
  | param (acc : List Char)
  deriving Repr, DecidableEq, BEq

/-- The lexer state: the tokens emitted so far (in reverse order) and the mode. -/
structure State where
  toks : List Token
  mode : Mode
  deriving Repr, DecidableEq, BEq

/-- The state before any input. -/
def State.init : State := ⟨[], .start⟩

/-! ## Character classes -/

def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isAsciiLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Characters that can start an identifier. Both dialects accept non-ASCII letters. -/
def isIdentStart (c : Char) : Bool := isAsciiLetter c || c == '_' || c.toNat ≥ 128

/-- Characters that can continue an identifier. -/
def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c || c == '$'

/-- Characters that start a quoted string or identifier in some dialect. -/
def isQuoteChar (c : Char) : Bool := c == '\'' || c == '"' || c == '`'

/-- Single-character operators and punctuation common to both dialects.
`-`, `/`, `.`, `#`, `?` and `$` are handled separately. -/
def isOpChar (c : Char) : Bool := "(),;+*<>=!|&^%~@:[]{}".toList.contains c

/-- What a MySQL escape sequence `\c` inside a string stands for.
Source: MySQL Reference Manual, "String Literals", table "Special Character
Escape Sequences". `\%` and `\_` keep their backslash; any other `\c` is `c`. -/
def mysqlUnescape (c : Char) : List Char :=
  match c with
  | '0' => ['\x00']
  | 'b' => ['\x08']
  | 'n' => ['\n']
  | 'r' => ['\r']
  | 't' => ['\t']
  | 'Z' => ['\x1a']
  | '%' => ['\\', '%']
  | '_' => ['\\', '_']
  | c => [c]

/-! ## The state machine

A step takes the current mode and one character. It returns the tokens it emits
(at most two, latest first) and the next mode. Steps never look at the tokens
emitted earlier, so lexing a suffix does not depend on what came before
(`run_toks`).
-/

/-- Prepend the tokens `ts` (emitted first) to the result of `r` (emitted later). -/
def emitThen (ts : List Token) (r : Except LexError (List Token × Mode)) :
    Except LexError (List Token × Mode) :=
  match r with
  | .ok (e, m) => .ok (e ++ ts, m)
  | .error x => .error x

/-- Process `c` between tokens. -/
def stepStart (d : Dialect) (c : Char) : Except LexError (List Token × Mode) :=
  if isWhitespace c then .ok ([], .start)
  else if c == '\'' then .ok ([], .str '\'' [])
  else if c == '"' then
    match d with
    | .postgres => .ok ([], .quotedIdent '"' [])
    | .mysql => .ok ([], .str '"' [])
  else if c == '`' then
    match d with
    | .postgres => .error (.unexpectedChar c)
    | .mysql => .ok ([], .quotedIdent '`' [])
  else if isIdentStart c then .ok ([], .word [c])
  else if isDigit c then .ok ([], .num .int [c])
  else if c == '.' then .ok ([], .dot)
  else if c == '-' then .ok ([], .dash)
  else if c == '/' then .ok ([], .slash)
  else if c == '$' then
    match d with
    | .postgres => .ok ([], .dollar)
    | .mysql => .error (.unsupported "identifier starting with $")
  else if c == '#' then
    match d with
    | .postgres => .ok ([.op c], .start)
    | .mysql => .ok ([], .lineComment)
  else if c == '?' then
    match d with
    | .postgres => .ok ([.op c], .start)
    | .mysql => .ok ([.param ['?']], .start)
  else if isOpChar c then .ok ([.op c], .start)
  else .error (.unexpectedChar c)

/-- Process `c` inside a block comment body, nested `depth` deep. -/
def stepBlock (d : Dialect) (depth : Nat) (c : Char) : Mode :=
  if c == '*' then .blockStar depth
  else if c == '/' && d == .postgres then .blockSlash depth
  else .block depth

/-- Process `c` inside a number literal. -/
def stepNum (d : Dialect) (phase : NumPhase) (acc : List Char) (c : Char) :
    Except LexError (List Token × Mode) :=
  let emit := emitThen [.num acc.reverse] (stepStart d c)
  let trailing := Except.error (.unsupported "number followed by an identifier character")
  match phase with
  | .int =>
    if isDigit c then .ok ([], .num .int (c :: acc))
    else if c == '.' then .ok ([], .num .frac (c :: acc))
    else if c == 'e' || c == 'E' then .ok ([], .num .expStart (c :: acc))
    else if isIdentCont c then trailing
    else emit
  | .frac =>
    if isDigit c then .ok ([], .num .frac (c :: acc))
    else if c == 'e' || c == 'E' then .ok ([], .num .expStart (c :: acc))
    else if isIdentCont c then trailing
    else emit
  | .expStart =>
    if isDigit c then .ok ([], .num .expDigits (c :: acc))
    else if c == '+' || c == '-' then .ok ([], .num .expSign (c :: acc))
    else .error (.unsupported "malformed exponent")
  | .expSign =>
    if isDigit c then .ok ([], .num .expDigits (c :: acc))
    else .error (.unsupported "malformed exponent")
  | .expDigits =>
    if isDigit c then .ok ([], .num .expDigits (c :: acc))
    else if isIdentCont c then trailing
    else emit

/-- Process one character: the tokens emitted (latest first) and the next mode. -/
def step (d : Dialect) (m : Mode) (c : Char) : Except LexError (List Token × Mode) :=
  if d == .postgres && c == '\x00' then .error (.unexpectedChar c) else
  match m with
  | .start => stepStart d c
  | .word acc =>
    if isIdentCont c then .ok ([], .word (c :: acc))
    else if isQuoteChar c then .error (.unsupported "prefixed literal")
    else emitThen [.word acc.reverse] (stepStart d c)
  | .num phase acc => stepNum d phase acc c
  | .dot =>
    if isDigit c then .ok ([], .num .frac [c, '.'])
    else emitThen [.op '.'] (stepStart d c)
  | .str q acc =>
    if c == q then .ok ([], .strQuote q acc)
    else if c == '\\' && d == .mysql then .ok ([], .strEsc q acc)
    else .ok ([], .str q (c :: acc))
  | .strQuote q acc =>
    if c == q then .ok ([], .str q (q :: acc))
    else emitThen [.str acc.reverse] (stepStart d c)
  | .strEsc q acc => .ok ([], .str q ((mysqlUnescape c).reverse ++ acc))
  | .quotedIdent q acc =>
    if c == q then .ok ([], .quotedIdentQuote q acc)
    else .ok ([], .quotedIdent q (c :: acc))
  | .quotedIdentQuote q acc =>
    if c == q then .ok ([], .quotedIdent q (q :: acc))
    else emitThen [.quotedIdent acc.reverse] (stepStart d c)
  | .dash =>
    if c == '-' then
      match d with
      | .postgres => .ok ([], .lineComment)
      | .mysql => .ok ([], .dashDash)
    else emitThen [.op '-'] (stepStart d c)
  | .dashDash =>
    -- MySQL: `--` starts a comment only if followed by whitespace or a control character.
    -- A newline right after `--` is that character and also ends the comment.
    if c == '\n' then .ok ([.comment], .start)
    else if c == '\x00' then .error (.unexpectedChar c)
    else if c.toNat < 32 || c == ' ' then .ok ([], .lineComment)
    else emitThen [.op '-', .op '-'] (stepStart d c)
  | .slash =>
    if c == '*' then
      match d with
      | .postgres => .ok ([], .block 1)
      | .mysql => .ok ([], .blockFirst)
    else emitThen [.op '/'] (stepStart d c)
  | .lineComment =>
    if c == '\x00' then .error (.unexpectedChar c)
    else if c == '\n' || (c == '\r' && d == .postgres) then .ok ([.comment], .start)
    else .ok ([], .lineComment)
  | .blockFirst =>
    if c == '\x00' then .error (.unexpectedChar c)
    else if c == '!' || c == '+' then .error (.unsupported "executable comment or optimizer hint")
    else .ok ([], stepBlock d 1 c)
  | .block depth =>
    if c == '\x00' then .error (.unexpectedChar c) else .ok ([], stepBlock d depth c)
  | .blockStar depth =>
    if c == '\x00' then .error (.unexpectedChar c)
    else if c == '/' then
      if depth ≤ 1 then .ok ([.comment], .start)
      else .ok ([], .block (depth - 1))
    else .ok ([], stepBlock d depth c)
  | .blockSlash depth =>
    if c == '\x00' then .error (.unexpectedChar c)
    else if c == '*' then .ok ([], .block (depth + 1))
    else .ok ([], stepBlock d depth c)
  | .dollar =>
    if isDigit c then .ok ([], .param [c, '$'])
    else .error (.unsupported "dollar-quoted string")
  | .param acc =>
    if isDigit c then .ok ([], .param (c :: acc))
    else if isIdentCont c then .error (.unsupported "parameter followed by an identifier character")
    else emitThen [.param acc.reverse] (stepStart d c)

/-- Run the state machine over a list of characters. -/
def run (d : Dialect) : State → List Char → Except LexError State
  | s, [] => .ok s
  | s, c :: cs =>
    match step d s.mode c with
    | .error e => .error e
    | .ok (e, m) => run d ⟨e ++ s.toks, m⟩ cs

/-- End of input in mode `m`: the pending token, if any, or an error for an unfinished
construct. -/
def finishMode (d : Dialect) (m : Mode) : Except LexError (List Token) :=
  match m with
  | .start => .ok []
  | .word acc => .ok [.word acc.reverse]
  | .num phase acc =>
    match phase with
    | .int | .frac | .expDigits => .ok [.num acc.reverse]
    | .expStart | .expSign => .error (.unsupported "malformed exponent")
  | .dot => .ok [.op '.']
  | .str .. | .strEsc .. => .error .unterminatedString
  | .strQuote _ acc => .ok [.str acc.reverse]
  | .quotedIdent .. => .error .unterminatedQuotedIdent
  | .quotedIdentQuote _ acc => .ok [.quotedIdent acc.reverse]
  | .dash => .ok [.op '-']
  | .dashDash =>
    match d with
    | .postgres => .ok [.comment]
    | .mysql => .error (.unsupported "-- at the end of the input")
  | .slash => .ok [.op '/']
  | .lineComment => .ok [.comment]
  | .blockFirst | .block _ | .blockStar _ | .blockSlash _ => .error .unterminatedComment
  | .dollar => .error (.unsupported "dollar-quoted string")
  | .param acc => .ok [.param acc.reverse]

/-- End of input: all tokens, in order. -/
def finish (d : Dialect) (s : State) : Except LexError (List Token) :=
  match finishMode d s.mode with
  | .ok e => .ok (e ++ s.toks).reverse
  | .error x => .error x

/-- Lex a list of characters. -/
def lexList (d : Dialect) (cs : List Char) : Except LexError (List Token) :=
  match run d .init cs with
  | .ok s => finish d s
  | .error e => .error e

/-- Lex a SQL string. -/
def lex (d : Dialect) (s : String) : Except LexError (List Token) :=
  lexList d s.toList

/-! ## Basic facts -/

/-- Lexing `a ++ b` is lexing `a`, then continuing with `b` from the state reached. -/
theorem run_append (d : Dialect) (s : State) (a b : List Char) :
    run d s (a ++ b) = (match run d s a with
      | .ok s' => run d s' b
      | .error e => .error e) := by
  induction a generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, run]
    cases step d s.mode c with
    | error e => rfl
    | ok r => exact ih _

/-- Put the tokens `T` behind the tokens of a result. -/
def shiftToks (T : List Token) : Except LexError State → Except LexError State
  | .ok s => .ok ⟨s.toks ++ T, s.mode⟩
  | .error e => .error e

/-- Lexing does not depend on the tokens emitted before: running from tokens `U ++ T`
is running from `U`, with `T` kept behind. -/
theorem run_shift (d : Dialect) (T : List Token) :
    ∀ (cs : List Char) (U : List Token) (m : Mode),
    run d ⟨U ++ T, m⟩ cs = shiftToks T (run d ⟨U, m⟩ cs)
  | [], _, _ => rfl
  | c :: cs, U, m => by
    simp only [run]
    cases step d m c with
    | error e => rfl
    | ok r =>
      obtain ⟨e, m'⟩ := r
      simp only
      rw [← List.append_assoc]
      exact run_shift d T cs (e ++ U) m'

/-- If running from no tokens reaches `⟨E, m'⟩`, running from tokens `T` reaches
`⟨E ++ T, m'⟩`. -/
theorem run_toks {d : Dialect} {cs : List Char} {m m' : Mode} {E : List Token}
    (h : run d ⟨[], m⟩ cs = .ok ⟨E, m'⟩) (T : List Token) :
    run d ⟨T, m⟩ cs = .ok ⟨E ++ T, m'⟩ := by
  have := run_shift d T cs [] m
  simp only [List.nil_append] at this
  rw [this, h]
  rfl

end LangSec.Sql
