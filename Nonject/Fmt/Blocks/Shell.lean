import Nonject.Fmt.Build
import Nonject.Fmt.Literal

/-!
# Building block: a POSIX shell command line (`sh -c`)

What `sh -c cmd` makes of `cmd`, up to argv: the words after quote removal, the
operators, and the IO numbers of redirections. It is the consumer of Python's
`subprocess.run(cmd, shell=True)`, Java's `Runtime.exec(new String[]{"sh", "-c", cmd})`
and Node's `child_process.exec(cmd)`.

Tokens:

* `word`: a word after quote removal;
* `op`: `;`, `&`, `|`, `(`, `)`, newline, `<` and `>` (one character each);
* `io`: the digits before a redirection (`2` in `2>err`), unquoted.

## What the block covers

Words made of plain characters, `'...'`, `"..."` (where `\` escapes `$`, `` ` ``,
`"` and `\`), and `\c` outside quotes; comments (`#` at the start of a word); and
command-name position: the first word of a command, and every word after a word
that contains `=` (an assignment such as `A=1 cmd`; any `=` counts, which errs on the
side of "command name").

## Fail closed

Errors, never guesses: expansions and substitutions (`$` and `` ` `` outside single
quotes); unquoted globbing and expansion characters (`*`, `?`, `[`, `~`, `{`, `}`, `!`);
here-documents (`<<`), process substitution (`<(`, `>(`), line continuation; control
characters outside quotes (except tab and newline) and NUL anywhere; a redirection
before or right after the command name; and an unquoted shell keyword (`if`, `for`,
...) as the command name.

## Places for values

Argument words, never the command name, and not right after a backslash. An empty
value between words gives no word at all, so a hole there needs a guard that writes
something for the empty value (`shlex.quote` writes `''`).

## Compared with

The version 1 shell model (`NonjectTest/Reference/Shell/`) on many texts, and through
it with `dash` and `bash` (`scripts/test-shells.sh`). Two differences are on purpose:
the version 1 model also rejects quoted keywords as the command name (`'if'`, which the
shell runs as a command named `if`), and also reads quoted digits as an IO number
(`'2'>f`, which the shell reads as the word `2` and a redirection).
-/

namespace Nonject.Fmt.Blocks.Sh

open Nonject.Fmt.Desc

/-- Where the lexer is in a word. -/
inductive Sub where
  | plain
  | sq
  | dq
  | esc
  | dqEsc
  deriving DecidableEq, Repr, Hashable

inductive St where
  /-- Between words. `cmd`: the next word is in command-name position. -/
  | between (cmd : Bool)
  /-- In a word. `eq`: the word is a command name and contains `=`. -/
  | word (cmd eq : Bool) (s : Sub)
  /-- In an argument word of unquoted digits only: maybe an IO number. -/
  | digits
  /-- In a command name of unquoted characters `p`, a prefix of a keyword. -/
  | kw (p : List Char)
  | comment
  /-- Just read the redirection operator `r`. -/
  | redir (r : Char)
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def keywords : List String :=
  ["if", "then", "else", "elif", "fi", "do", "done", "case", "esac", "while", "until",
   "for", "in", "function", "select", "time", "coproc"]

def kwPrefixes : List (List Char) := (prefixes keywords).filter (· ≠ [])

def isKeyword (p : List Char) : Bool := keywords.contains (String.ofList p)

def blanks : List Char := [' ', '\t']
def opChars : List Char := ['\n', ';', '&', '|', '(', ')']
def ctrlChars : List Char :=
  ((List.range 32).filter (fun n => n != 9 && n != 10)).map Char.ofNat ++ [Char.ofNat 127]
def globChars : List Char := ['*', '?', '[', '~', '{', '}', '!']

def subs : List Sub := [.plain, .sq, .dq, .esc, .dqEsc]

def all : List St :=
  [.between true, .between false] ++
  subs.map (.word false false) ++ subs.map (.word true false) ++ subs.map (.word true true) ++
  [.digits] ++ kwPrefixes.map .kw ++ [.comment, .redir '<', .redir '>']

def op (c : Char) : Tok := ⟨"op", [c]⟩

/-- The rules every state outside quotes has: expansions, control characters, globbing. -/
def unquotedFails : List (List Char × SAct St) :=
  [(['$', '`'], .fail "expansion or command substitution"),
   (ctrlChars, .fail "control character"),
   (globChars, .fail "unquoted globbing or expansion character")]

/-- After an `=` in a command name. -/
def eqRule (cmd eq : Bool) (out : Desc.Out) (s : Sub) : List (List Char × SAct St) :=
  if cmd && !eq then [(['='], .go [] out (.word true true s))] else []

def quoteRules (cmd eq : Bool) : List (List Char × SAct St) :=
  [(['\''], .drop (.word cmd eq .sq)), (['"'], .drop (.word cmd eq .dq)),
   (['\\'], .drop (.word cmd eq .esc))]

def state : St → SState St
  | .between cmd =>
    { name := if cmd then "before a command name" else "between words", kind := some "word"
      rules := [(blanks, .drop (.between cmd))] ++ quoteRules cmd false ++
        opChars.map (fun c => ([c], .go [op c] .drop (.between true))) ++
        (if cmd then [(['<', '>'], .fail "redirection before the command name")]
          else [(['<'], .drop (.redir '<')), (['>'], .drop (.redir '>'))]) ++
        [(['#'], .drop .comment)] ++ unquotedFails ++
        (if cmd then
          (kwPrefixes.filter (·.length == 1)).map (fun p => (p, .keep (.kw p))) ++
          [(['='], .keep (.word true true .plain))]
        else [(digitChars, .keep .digits)])
      dflt := .keep (.word cmd false .plain)
      atEnd := .drop []
      hole := !cmd }
  | .word cmd eq .plain =>
    { name := if cmd then "in a command name" else "in a word", kind := some "word"
      rules := quoteRules cmd eq ++
        [(blanks ++ opChars, .close (.between (cmd && eq))),
         (['<', '>'], if cmd then .fail "redirection directly after the command name"
           else .close (.between false))] ++
        unquotedFails ++ eqRule cmd eq .keep .plain
      dflt := .keep (.word cmd eq .plain)
      hole := !cmd }
  | .word cmd eq .sq =>
    { name := "in '...'", kind := some "word"
      rules := [(['\''], .drop (.word cmd eq .plain)), (['\x00'], .fail "NUL")] ++
        eqRule cmd eq .keep .sq
      dflt := .keep (.word cmd eq .sq)
      atEnd := .fail "unterminated quote"
      hole := !cmd }
  | .word cmd eq .dq =>
    { name := "in \"...\"", kind := some "word"
      rules := [(['"'], .drop (.word cmd eq .plain)), (['\\'], .drop (.word cmd eq .dqEsc)),
        (['$', '`'], .fail "expansion or command substitution in double quotes"),
        (['\x00'], .fail "NUL")] ++ eqRule cmd eq .keep .dq
      dflt := .keep (.word cmd eq .dq)
      atEnd := .fail "unterminated quote"
      hole := !cmd }
  | .word cmd eq .esc =>
    { name := "after \\", kind := some "word"
      rules := [(['\n'], .fail "line continuation"), (['\x00'], .fail "NUL")] ++
        eqRule cmd eq .keep .plain
      dflt := .keep (.word cmd eq .plain)
      atEnd := .fail "backslash at the end of the input"
      hole := false }
  | .word cmd eq .dqEsc =>
    { name := "after \\ in \"...\"", kind := some "word"
      rules := [(['\n'], .fail "line continuation"), (['\x00'], .fail "NUL"),
        (['$', '`', '"', '\\'], .keep (.word cmd eq .dq))] ++
        eqRule cmd eq (.prefixed ['\\']) .dq
      dflt := .go [] (.prefixed ['\\']) (.word cmd eq .dq)
      atEnd := .fail "unterminated quote"
      hole := false }
  | .digits =>
    { name := "in a word of digits", kind := some "word"
      rules := [(digitChars, .keep .digits)] ++ quoteRules false false ++
        [(blanks ++ opChars, .close (.between false)),
         (['<', '>'], .emit (some "io") [] (.between false))] ++ unquotedFails
      dflt := .keep (.word false false .plain) }
  | .kw p =>
    let ends : SAct St := if isKeyword p then .fail "shell keyword as the command name"
      else .close (.between false)
    { name := s!"in a command name {repr (String.ofList p)}", kind := some "word"
      rules := (kwPrefixes.filterMap fun q =>
          if q.length == p.length + 1 && q.take p.length == p then
            q.getLast?.map fun c => ([c], .keep (.kw q))
          else none) ++
        quoteRules true false ++
        [(blanks ++ opChars, ends),
         (['<', '>'], .fail "redirection directly after the command name")] ++
        unquotedFails ++ [(['='], .keep (.word true true .plain))]
      dflt := .keep (.word true false .plain)
      atEnd := if isKeyword p then .fail "shell keyword as the command name" else .close []
      hole := false }
  | .comment =>
    { name := "in a comment"
      rules := [(['\n'], .go [op '\n'] .drop (.between true)), (['\x00'], .fail "NUL")]
      dflt := .drop .comment
      atEnd := .drop []
      hole := false }
  | .redir r =>
    { name := s!"after {r}"
      rules := [(['('], .fail "process substitution"), (['\x00'], .fail "NUL")] ++
        (if r = '<' then [(['<'], .fail "here-document")] else [])
      dflt := .emit none [op r] (.between false)
      atEnd := .fail "redirection without a target"
      hole := false }

/-- `command`, with the state table still to be built. -/
def commandBuilt : Desc :=
  { build "sh -c command line" all (.between true) state with
    valid := fun c => c != '\x00'
    attacks := ["x; id #", "x' ; id #", "x$(id)", "a b", "", "-x", "2", "if"]
    sample := "a"
    markers := ["op", "io"] }

set_option maxRecDepth 100000 in
/-- `sh -c`: a POSIX shell command line; the state table as a literal (`Fmt.Literal`). -/
@[implemented_by commandBuilt]
def command : Desc :=
  { commandBuilt with states := states_of% commandBuilt, init := init_of% commandBuilt }

/-! ## Empty quotes inside a word -/

open Nonject.Core

/-- Whether `''` leads from the state `q` back to it and adds nothing. -/
def quotesBack (q : Nat) : Bool :=
  match command.act q '\'' with
  | .go [] .drop p => decide (command.act p '\'' = .go [] .drop q)
  | _ => false

theorem quotesBack_of_name : ∀ q < command.states.size,
    (command.st q).name = "in '...'" ∨ (command.st q).name = "in a word" → quotesBack q = true := by
  decide +kernel

/-- **`''` inside a word means nothing**: in `'...'` it closes and opens the quotes, and
between unquoted characters it is an empty piece of the word. -/
theorem run_quotes {s : command.lexer.State}
    (h : (command.st s.mode.q).name = "in '...'" ∨ (command.st s.mode.q).name = "in a word") :
    Lexer.run command.lexer s ['\'', '\''] = .ok s := by
  obtain ⟨toks, q, acc, buf, stk⟩ := s
  have hq : q < command.states.size := by
    refine Decidable.byContradiction fun hn => ?_
    simp [Desc.st_eq, Array.getElem?_eq_none (Nat.le_of_not_lt hn), Desc.dead] at h
  have hb := quotesBack_of_name q hq h
  unfold quotesBack at hb
  split at hb
  next p hp =>
    have hp2 := of_decide_eq_true hb
    simp [Lexer.run, Desc.lexer, Desc.step, Desc.step1, Desc.exec, Desc.goTo, Desc.outStep, hp, hp2]
    rfl
  next => cases hb

end Nonject.Fmt.Blocks.Sh
