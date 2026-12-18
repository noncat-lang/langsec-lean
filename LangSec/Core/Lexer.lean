/-!
# Generic lexers

The SQL model in `LangSec/Sql/` was the first target. For further targets (shell
commands, HTML) the same proof structure is reused through this module and
`LangSec/Core/Context.lean`, `LangSec/Core/Site.lean`, `LangSec/Core/Spec.lean`.

A `Lexer` is a state machine that reads one character per step and returns the
tokens it emits (latest first) and the next mode, or an error. Errors are how a
model fails closed: whatever the model does not describe is an error, never a
guess.

`run_append` and `run_toks` are the two facts every confinement proof uses:
lexing `a ++ b` is lexing `a`, then `b`; and lexing does not depend on the
tokens emitted before.
-/

namespace LangSec.Core

/-- Prepend the tokens `ts` (emitted first) to the result of a step `r` (emitted later). -/
def emitThen {Tok Mode Err : Type} (ts : List Tok) (r : Except Err (List Tok × Mode)) :
    Except Err (List Tok × Mode) :=
  match r with
  | .ok (e, m) => .ok (e ++ ts, m)
  | .error x => .error x

/-- A lexer model. `finish` is called at the end of the input and returns the pending
tokens, latest first. -/
structure Lexer where
  Tok : Type
  Mode : Type
  Err : Type
  tokEq : DecidableEq Tok
  init : Mode
  step : Mode → Char → Except Err (List Tok × Mode)
  finish : Mode → Except Err (List Tok)

instance (L : Lexer) : DecidableEq L.Tok := L.tokEq

namespace Lexer

variable (L : Lexer)

/-- The tokens emitted so far (latest first) and the current mode. -/
structure State where
  toks : List L.Tok
  mode : L.Mode

/-- Run the state machine over a list of characters. -/
def run : L.State → List Char → Except L.Err L.State
  | s, [] => .ok s
  | s, c :: cs =>
    match L.step s.mode c with
    | .error e => .error e
    | .ok (e, m) => run ⟨e ++ s.toks, m⟩ cs

/-- End of input: all tokens, in order. -/
def finishState (s : L.State) : Except L.Err (List L.Tok) :=
  match L.finish s.mode with
  | .ok e => .ok (e ++ s.toks).reverse
  | .error x => .error x

/-- Lex a list of characters. -/
def lexList (cs : List Char) : Except L.Err (List L.Tok) :=
  match run L ⟨[], L.init⟩ cs with
  | .ok s => finishState L s
  | .error e => .error e

/-- Lex a string. -/
def lex (s : String) : Except L.Err (List L.Tok) := lexList L s.toList

variable {L}

theorem run_append (s : L.State) (a b : List Char) :
    run L s (a ++ b) = (match run L s a with
      | .ok s' => run L s' b
      | .error e => .error e) := by
  induction a generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, run]
    cases L.step s.mode c with
    | error e => rfl
    | ok r => exact ih _

/-- Put the tokens `T` behind the tokens of a result. -/
def shiftToks (T : List L.Tok) : Except L.Err L.State → Except L.Err L.State
  | .ok s => .ok ⟨s.toks ++ T, s.mode⟩
  | .error e => .error e

theorem run_shift (T : List L.Tok) :
    ∀ (cs : List Char) (U : List L.Tok) (m : L.Mode),
    run L ⟨U ++ T, m⟩ cs = shiftToks T (run L ⟨U, m⟩ cs)
  | [], _, _ => rfl
  | c :: cs, U, m => by
    simp only [run]
    cases L.step m c with
    | error e => rfl
    | ok r =>
      obtain ⟨e, m'⟩ := r
      simp only
      rw [← List.append_assoc]
      exact run_shift T cs (e ++ U) m'

/-- Lexing does not depend on the tokens emitted before. -/
theorem run_toks {cs : List Char} {m m' : L.Mode} {E : List L.Tok}
    (h : run L ⟨[], m⟩ cs = .ok ⟨E, m'⟩) (T : List L.Tok) :
    run L ⟨T, m⟩ cs = .ok ⟨E ++ T, m'⟩ := by
  have := run_shift T cs [] m
  simp only [List.nil_append] at this
  rw [this, h]
  rfl

/-- A step that emits `ts` and then behaves like a step from `m'`. -/
theorem run_emitThen {m m' : L.Mode} {c : Char} {ts : List L.Tok}
    (h : L.step m c = emitThen ts (L.step m' c)) (T : List L.Tok) (cs : List Char) :
    run L ⟨T, m⟩ (c :: cs) = run L ⟨ts ++ T, m'⟩ (c :: cs) := by
  simp only [run, h]
  cases L.step m' c with
  | error e => rfl
  | ok r =>
    obtain ⟨e, m''⟩ := r
    simp [emitThen]

end Lexer

end LangSec.Core
