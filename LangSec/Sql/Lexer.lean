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
* control characters outside strings and comments, and NUL anywhere in PostgreSQL.

## Simplifications

These do not change which characters belong to which token, so they do not
affect confinement:

* operators are single-character tokens (`<=` lexes as `<`, `=`);
* whitespace is dropped;
* PostgreSQL's concatenation of string literals separated by a newline is not
  modelled: they stay separate tokens;
* keywords are not distinguished from identifiers.

## Structure

The lexer is a state machine that reads one character per step (`step`).
`run` folds `step` over a list of characters, and `run_append` states that
lexing `a ++ b` is lexing `a`, then continuing with `b`. That is the shape the
confinement proofs for query templates will use.
-/

namespace LangSec.Sql

/-- The SQL dialects covered by v1. -/
inductive Dialect where
  | postgres
  | mysql
  deriving Repr, DecidableEq, BEq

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

/-! ## The state machine -/

/-- Process `c` between tokens. -/
def stepStart (d : Dialect) (toks : List Token) (c : Char) : Except LexError State :=
  if isWhitespace c then .ok ⟨toks, .start⟩
  else if c == '\'' then .ok ⟨toks, .str '\'' []⟩
  else if c == '"' then
    match d with
    | .postgres => .ok ⟨toks, .quotedIdent '"' []⟩
    | .mysql => .ok ⟨toks, .str '"' []⟩
  else if c == '`' then
    match d with
    | .postgres => .error (.unexpectedChar c)
    | .mysql => .ok ⟨toks, .quotedIdent '`' []⟩
  else if isIdentStart c then .ok ⟨toks, .word [c]⟩
  else if isDigit c then .ok ⟨toks, .num .int [c]⟩
  else if c == '.' then .ok ⟨toks, .dot⟩
  else if c == '-' then .ok ⟨toks, .dash⟩
  else if c == '/' then .ok ⟨toks, .slash⟩
  else if c == '$' then
    match d with
    | .postgres => .ok ⟨toks, .dollar⟩
    | .mysql => .error (.unsupported "identifier starting with $")
  else if c == '#' then
    match d with
    | .postgres => .ok ⟨.op c :: toks, .start⟩
    | .mysql => .ok ⟨toks, .lineComment⟩
  else if c == '?' then
    match d with
    | .postgres => .ok ⟨.op c :: toks, .start⟩
    | .mysql => .ok ⟨.param ['?'] :: toks, .start⟩
  else if isOpChar c then .ok ⟨.op c :: toks, .start⟩
  else .error (.unexpectedChar c)

/-- Process `c` inside a block comment body, nested `depth` deep. -/
def stepBlock (d : Dialect) (toks : List Token) (depth : Nat) (c : Char) : State :=
  if c == '*' then ⟨toks, .blockStar depth⟩
  else if c == '/' && d == .postgres then ⟨toks, .blockSlash depth⟩
  else ⟨toks, .block depth⟩

/-- Process `c` inside a number literal. -/
def stepNum (d : Dialect) (toks : List Token) (phase : NumPhase) (acc : List Char) (c : Char) :
    Except LexError State :=
  let emit := stepStart d (.num acc.reverse :: toks) c
  let trailing := Except.error (.unsupported "number followed by an identifier character")
  match phase with
  | .int =>
    if isDigit c then .ok ⟨toks, .num .int (c :: acc)⟩
    else if c == '.' then .ok ⟨toks, .num .frac (c :: acc)⟩
    else if c == 'e' || c == 'E' then .ok ⟨toks, .num .expStart (c :: acc)⟩
    else if isIdentCont c then trailing
    else emit
  | .frac =>
    if isDigit c then .ok ⟨toks, .num .frac (c :: acc)⟩
    else if c == 'e' || c == 'E' then .ok ⟨toks, .num .expStart (c :: acc)⟩
    else if isIdentCont c then trailing
    else emit
  | .expStart =>
    if isDigit c then .ok ⟨toks, .num .expDigits (c :: acc)⟩
    else if c == '+' || c == '-' then .ok ⟨toks, .num .expSign (c :: acc)⟩
    else .error (.unsupported "malformed exponent")
  | .expSign =>
    if isDigit c then .ok ⟨toks, .num .expDigits (c :: acc)⟩
    else .error (.unsupported "malformed exponent")
  | .expDigits =>
    if isDigit c then .ok ⟨toks, .num .expDigits (c :: acc)⟩
    else if isIdentCont c then trailing
    else emit

/-- Process one character. -/
def step (d : Dialect) (s : State) (c : Char) : Except LexError State :=
  if d == .postgres && c == '\x00' then .error (.unexpectedChar c) else
  let toks := s.toks
  match s.mode with
  | .start => stepStart d toks c
  | .word acc =>
    if isIdentCont c then .ok ⟨toks, .word (c :: acc)⟩
    else if isQuoteChar c then .error (.unsupported "prefixed literal")
    else stepStart d (.word acc.reverse :: toks) c
  | .num phase acc => stepNum d toks phase acc c
  | .dot =>
    if isDigit c then .ok ⟨toks, .num .frac [c, '.']⟩
    else stepStart d (.op '.' :: toks) c
  | .str q acc =>
    if c == q then .ok ⟨toks, .strQuote q acc⟩
    else if c == '\\' && d == .mysql then .ok ⟨toks, .strEsc q acc⟩
    else .ok ⟨toks, .str q (c :: acc)⟩
  | .strQuote q acc =>
    if c == q then .ok ⟨toks, .str q (q :: acc)⟩
    else stepStart d (.str acc.reverse :: toks) c
  | .strEsc q acc => .ok ⟨toks, .str q ((mysqlUnescape c).reverse ++ acc)⟩
  | .quotedIdent q acc =>
    if c == q then .ok ⟨toks, .quotedIdentQuote q acc⟩
    else .ok ⟨toks, .quotedIdent q (c :: acc)⟩
  | .quotedIdentQuote q acc =>
    if c == q then .ok ⟨toks, .quotedIdent q (q :: acc)⟩
    else stepStart d (.quotedIdent acc.reverse :: toks) c
  | .dash =>
    if c == '-' then
      match d with
      | .postgres => .ok ⟨toks, .lineComment⟩
      | .mysql => .ok ⟨toks, .dashDash⟩
    else stepStart d (.op '-' :: toks) c
  | .dashDash =>
    -- MySQL: `--` starts a comment only if followed by whitespace or a control character.
    if c.toNat < 32 || c == ' ' then .ok ⟨toks, .lineComment⟩
    else stepStart d (.op '-' :: .op '-' :: toks) c
  | .slash =>
    if c == '*' then
      match d with
      | .postgres => .ok ⟨toks, .block 1⟩
      | .mysql => .ok ⟨toks, .blockFirst⟩
    else stepStart d (.op '/' :: toks) c
  | .lineComment =>
    if c == '\n' || (c == '\r' && d == .postgres) then .ok ⟨.comment :: toks, .start⟩
    else .ok ⟨toks, .lineComment⟩
  | .blockFirst =>
    if c == '!' || c == '+' then .error (.unsupported "executable comment or optimizer hint")
    else .ok (stepBlock d toks 1 c)
  | .block depth => .ok (stepBlock d toks depth c)
  | .blockStar depth =>
    if c == '/' then
      if depth ≤ 1 then .ok ⟨.comment :: toks, .start⟩
      else .ok ⟨toks, .block (depth - 1)⟩
    else .ok (stepBlock d toks depth c)
  | .blockSlash depth =>
    if c == '*' then .ok ⟨toks, .block (depth + 1)⟩
    else .ok (stepBlock d toks depth c)
  | .dollar =>
    if isDigit c then .ok ⟨toks, .param [c, '$']⟩
    else .error (.unsupported "dollar-quoted string")
  | .param acc =>
    if isDigit c then .ok ⟨toks, .param (c :: acc)⟩
    else if isIdentCont c then .error (.unsupported "parameter followed by an identifier character")
    else stepStart d (.param acc.reverse :: toks) c

/-- Run the state machine over a list of characters. -/
def run (d : Dialect) : State → List Char → Except LexError State
  | s, [] => .ok s
  | s, c :: cs => step d s c >>= fun s' => run d s' cs

/-- End of input: flush the pending token, or reject an unfinished construct. -/
def finish (d : Dialect) (s : State) : Except LexError (List Token) :=
  let toks := s.toks
  let done (t : Token) := Except.ok (t :: toks).reverse
  match s.mode with
  | .start => .ok toks.reverse
  | .word acc => done (.word acc.reverse)
  | .num phase acc =>
    match phase with
    | .int | .frac | .expDigits => done (.num acc.reverse)
    | .expStart | .expSign => .error (.unsupported "malformed exponent")
  | .dot => done (.op '.')
  | .str .. | .strEsc .. => .error .unterminatedString
  | .strQuote _ acc => done (.str acc.reverse)
  | .quotedIdent .. => .error .unterminatedQuotedIdent
  | .quotedIdentQuote _ acc => done (.quotedIdent acc.reverse)
  | .dash => done (.op '-')
  | .dashDash =>
    match d with
    | .postgres => done .comment
    | .mysql => .error (.unsupported "-- at the end of the input")
  | .slash => done (.op '/')
  | .lineComment => done .comment
  | .blockFirst | .block _ | .blockStar _ | .blockSlash _ => .error .unterminatedComment
  | .dollar => .error (.unsupported "dollar-quoted string")
  | .param acc => done (.param acc.reverse)

/-- Lex a list of characters. -/
def lexList (d : Dialect) (cs : List Char) : Except LexError (List Token) :=
  run d .init cs >>= finish d

/-- Lex a SQL string. -/
def lex (d : Dialect) (s : String) : Except LexError (List Token) :=
  lexList d s.toList

/-! ## Basic facts -/

/-- Lexing `a ++ b` is lexing `a`, then continuing with `b` from the state reached. -/
theorem run_append (d : Dialect) (s : State) (a b : List Char) :
    run d s (a ++ b) = (run d s a >>= fun s' => run d s' b) := by
  induction a generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, run]
    cases step d s c with
    | error e => rfl
    | ok s' => exact ih s'

end LangSec.Sql
