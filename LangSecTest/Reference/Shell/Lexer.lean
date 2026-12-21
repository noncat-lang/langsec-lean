import LangSecTest.Reference.Core.Spec

/-!
# Shell command lexer model

A word-level model of a POSIX shell command line, as passed to `sh -c` (for
example by Python's `subprocess.run(cmd, shell=True)`, Java's
`Runtime.exec(new String[]{"sh", "-c", cmd})` or Node's `child_process.exec`).
The security property is about argv: the command splits into exactly the
intended words, and each hole's value is part of exactly one argument word.

## What the model covers

* words made of plain characters, `'...'` (everything literal), `"..."` (with
  `\` escaping `$`, `` ` ``, `"` and `\`), and `\c` outside quotes;
* the operators `;`, `&`, `|`, `(`, `)` and newline (single-character tokens), and
  the redirections `<` and `>`; a word of digits directly before them is an
  IO number (`2>err`);
* comments: `#` at the start of a word, up to the newline;
* whether a word is the command name: the first word of a command, and every
  word after a word that contains `=` (an assignment such as `A=1 cmd`).

## Fail closed

Everything else is an error, never a guess:

* expansions and substitutions: `$` and `` ` `` outside single quotes;
* globbing and other expansions outside quotes: `*`, `?`, `[`, `~`, `{`, `}`, `!`;
* here-documents (`<<`), process substitution (`<(`, `>(`), line continuation
  (`\` before a newline);
* control characters outside quotes (except tab and newline), and NUL anywhere:
  argv cannot hold NUL;
* a redirection before the command name, and shell keywords (`if`, `for`, ...)
  as the command name: the model covers simple commands only.

## What is not covered

Confinement is about argv. Whether a program treats an argument as code or as
an option is its own business: `sh -c "$1"`, `eval`, `find -exec`, `ssh host
cmd`, or a value starting with `-` (put `--` before it). Those are semantic
questions, as `LIKE` wildcards are for SQL.
-/

namespace LangSec.Shell

/-- A token: a word (after quote removal), an operator, or an IO number (`2` in `2>`). -/
inductive Tok where
  | word (s : List Char)
  | op (c : Char)
  | ioNum (s : List Char)
  deriving Repr, DecidableEq

inductive Err where
  | unterminatedQuote
  | unsupported (what : String)
  | unexpectedChar (c : Char)
  deriving Repr

/-- Where the lexer is in a word. -/
inductive WSub where
  /-- Between words: no word started. -/
  | none
  /-- In a word, outside quotes. -/
  | plain
  /-- Inside `'...'`. -/
  | sq
  /-- Inside `"..."`. -/
  | dq
  /-- After `\` outside quotes. -/
  | esc
  /-- After `\` inside `"..."`. -/
  | dqEsc
  deriving Repr, DecidableEq

inductive Mode where
  /-- In or before a word. `cmd`: the word is in command-name position. -/
  | word (cmd : Bool) (s : WSub) (acc : List Char)
  | comment
  /-- Just read the redirection operator `r`. -/
  | redir (cmd : Bool) (r : Char)
  deriving Repr, DecidableEq

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- Characters that end a word and become an operator token. -/
def opChars : List Char := ['\n', ';', '&', '|', '(', ')']

/-- Control characters other than tab and newline, and DEL. -/
def ctrlChars : List Char :=
  ((List.range 32).filter (fun n => n != 9 && n != 10)).map Char.ofNat ++ [Char.ofNat 127]

/-- Characters that are not plain outside quotes. -/
def unquotedSpecials : List Char :=
  [' ', '\t', '<', '>', '\'', '"', '\\', '$', '`', '*', '?', '[', '~', '{', '}', '!'] ++
    opChars ++ ctrlChars

/-- Shell keywords: the model rejects them as command names. -/
def keywords : List String :=
  ["if", "then", "else", "elif", "fi", "do", "done", "case", "esac", "while", "until",
   "for", "in", "function", "select", "time", "coproc"]

/-- The lexer inside a word, without the accumulator: the next sub-mode and the characters
the word gets (reversed), or `none` if `c` ends the word or is not covered. -/
def sub : WSub → Char → Option (WSub × List Char)
  | .none, c =>
    if isBlank c then some (.none, [])
    else if c = '\'' then some (.sq, [])
    else if c = '"' then some (.dq, [])
    else if c = '\\' then some (.esc, [])
    else if c ∈ '#' :: unquotedSpecials then none
    else some (.plain, [c])
  | .plain, c =>
    if c = '\'' then some (.sq, [])
    else if c = '"' then some (.dq, [])
    else if c = '\\' then some (.esc, [])
    else if c ∈ unquotedSpecials then none
    else some (.plain, [c])
  | .sq, c =>
    if c = '\'' then some (.plain, [])
    else if c = '\x00' then none
    else some (.sq, [c])
  | .dq, c =>
    if c = '"' then some (.plain, [])
    else if c = '\\' then some (.dqEsc, [])
    else if c = '$' ∨ c = '`' ∨ c = '\x00' then none
    else some (.dq, [c])
  | .esc, c =>
    if c = '\n' ∨ c = '\x00' then none
    else some (.plain, [c])
  | .dqEsc, c =>
    if c = '\n' ∨ c = '\x00' then none
    else if c = '$' ∨ c = '`' ∨ c = '"' ∨ c = '\\' then some (.dq, [c])
    else some (.dq, [c, '\\'])

/-- Between words, a character that `sub` does not take. -/
def stepNoneSpecial (cmd : Bool) (c : Char) : Except Err (List Tok × Mode) :=
  if c ∈ opChars then .ok ([.op c], .word true .none [])
  else if c = '<' ∨ c = '>' then
    if cmd then .error (.unsupported "redirection before the command name")
    else .ok ([], .redir cmd c)
  else if c = '#' then .ok ([], .comment)
  else if c = '$' ∨ c = '`' then .error (.unsupported "expansion or command substitution")
  else if c ∈ ctrlChars then .error (.unexpectedChar c)
  else .error (.unsupported s!"unquoted {repr c} (globbing or expansion)")

/-- A step between words. -/
def stepNone (cmd : Bool) (acc : List Char) (c : Char) : Except Err (List Tok × Mode) :=
  match sub .none c with
  | some (s', δ) => .ok ([], .word cmd s' (δ ++ acc))
  | none => stepNoneSpecial cmd c

/-- The word `acc` ends before `c`. -/
def endWord (cmd : Bool) (acc : List Char) (c : Char) : Except Err (List Tok × Mode) :=
  if cmd then
    if keywords.contains (String.ofList acc.reverse) then
      .error (.unsupported "shell keyword as the command name")
    else Core.emitThen [.word acc.reverse] (stepNone (acc.contains '=') [] c)
  else Core.emitThen [.word acc.reverse] (stepNone false [] c)

/-- A step in a word. -/
def stepWord (cmd : Bool) (s : WSub) (acc : List Char) (c : Char) :
    Except Err (List Tok × Mode) :=
  match sub s c with
  | some (s', δ) => .ok ([], .word cmd s' (δ ++ acc))
  | none =>
    match s with
    | .none => stepNoneSpecial cmd c
    | .plain =>
      if isBlank c || c ∈ opChars then endWord cmd acc c
      else if c = '<' ∨ c = '>' then
        if cmd then .error (.unsupported "redirection directly after the command name")
        else if acc.all Char.isDigit then .ok ([.ioNum acc.reverse], .redir false c)
        else .ok ([.word acc.reverse], .redir false c)
      else if c = '$' ∨ c = '`' then .error (.unsupported "expansion or command substitution")
      else if c ∈ ctrlChars then .error (.unexpectedChar c)
      else .error (.unsupported s!"unquoted {repr c} (globbing or expansion)")
    | .dq => .error (.unsupported "expansion or command substitution in double quotes")
    | .esc | .dqEsc => .error (.unsupported "line continuation")
    | .sq => .error (.unexpectedChar c)

/-- One step of the lexer. -/
def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  if c = '\x00' then .error (.unexpectedChar c) else
  match m with
  | .word cmd s acc => stepWord cmd s acc c
  | .comment => if c = '\n' then .ok ([.op '\n'], .word true .none []) else .ok ([], .comment)
  | .redir cmd r =>
    if c = '(' then .error (.unsupported "process substitution")
    else if r = '<' ∧ c = '<' then .error (.unsupported "here-document")
    else
      match stepNone cmd [] c with
      | .ok (e, m') => .ok (e ++ [.op r], m')
      | .error x => .error x

/-- End of input: the pending tokens, latest first. -/
def finish : Mode → Except Err (List Tok)
  | .word _ .none _ => .ok []
  | .word cmd .plain acc =>
    if cmd && keywords.contains (String.ofList acc.reverse) then
      .error (.unsupported "shell keyword as the command name")
    else .ok [.word acc.reverse]
  | .word _ .sq _ | .word _ .dq _ | .word _ .dqEsc _ => .error .unterminatedQuote
  | .word _ .esc _ => .error (.unsupported "backslash at the end of the input")
  | .comment => .ok []
  | .redir .. => .error (.unsupported "redirection without a target")

end LangSec.Shell
