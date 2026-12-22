import NonjectTest.Reference.Shell.Lexer

/-!
# The shell model as a nonject language

The places where a value may go are argument words (never the command name):
between words, in an unquoted word, inside `'...'` or inside `"..."`. A value
must be part of exactly one argument word, and the word's content is the value
with the constant text around it.

Holes between words need care: an empty value there produces no word at all,
so a table encoder is never safe there (its counterexample is the empty value).
`shlexQuote` writes `''` for the empty value and is safe.
-/

namespace Nonject.Shell

open Nonject.Core

/-- The shell model as a generic lexer. The input starts in command-name position. -/
def lexer : Core.Lexer where
  Tok := Tok
  Mode := Mode
  Err := Err
  tokEq := inferInstance
  init := .word true .none []
  step := step
  finish := finish

theorem sub_nul (s : WSub) : sub s '\x00' = none := by
  cases s <;> decide

/-- How an argument word ends: a blank or an operator ends it, and is lexed again. -/
def leave : WSub → Char → Option (Leave lexer Unit)
  | .plain, c =>
    if isBlank c || c ∈ opChars then some (.reprocess fun _ => .word false .none []) else none
  | _, _ => none

def recognize : Mode → Except String (WSub × Unit × List Char)
  | .word false s acc =>
    match s with
    | .none | .plain | .sq | .dq => .ok (s, (), acc)
    | .esc | .dqEsc => .error "the hole comes right after a backslash"
  | .word true .. => .error "the hole would be (part of) the command name"
  | .comment => .error "the hole is inside a comment"
  | .redir .. => .error "the hole comes right after a redirection operator; put a space before it"

def holeCtx : WSub → Bool
  | .none | .plain | .sq | .dq => true
  | .esc | .dqEsc => false

def after : WSub → WSub
  | .none => .plain
  | s => s

def specials : WSub → List Char
  | .none => '#' :: unquotedSpecials
  | .plain => unquotedSpecials
  | .sq => ['\'']
  | .dq => ['"', '\\', '$', '`']
  | .esc | .dqEsc => []

theorem plain_sub {s : WSub} {c : Char} (hs : holeCtx s = true) (hv : (c != '\x00') = true)
    (hc : c ∉ specials s) : sub s c = some (after s, [c]) := by
  have hn : c ≠ '\x00' := by simpa using hv
  have ne : ∀ x ∈ specials s, c ≠ x := fun x hx hcx => hc (hcx ▸ hx)
  cases s with
  | none =>
    have h1 := ne ' ' (by decide)
    have h2 := ne '\t' (by decide)
    have h3 : c ∉ unquotedSpecials := fun h => hc (List.mem_cons_of_mem _ h)
    simp [sub, isBlank, h1, h2, ne '\'' (by decide), ne '"' (by decide), ne '\\' (by decide),
      ne '#' (by decide), h3, after]
  | plain =>
    have h3 : c ∉ unquotedSpecials := hc
    simp [sub, ne '\'' (by decide), ne '"' (by decide), ne '\\' (by decide), h3, after]
  | sq => simp [sub, ne '\'' (by decide), hn, after]
  | dq =>
    simp [sub, ne '"' (by decide), ne '\\' (by decide), ne '$' (by decide), ne '`' (by decide),
      hn, after]
  | esc | dqEsc => simp [holeCtx] at hs

theorem step_word_of_sub {s s' : WSub} {c : Char} {δ : List Char} (h : sub s c = some (s', δ))
    (acc : List Char) :
    step (.word false s acc) c = .ok ([], .word false s' (δ ++ acc)) := by
  have hc : c ≠ '\x00' := by
    rintro rfl
    rw [sub_nul] at h
    contradiction
  simp only [step, hc, ite_false, stepWord, h]

theorem leave_ok {s : WSub} {c : Char} {k : Unit → Mode}
    (h : leave s c = some (.reprocess k)) (acc : List Char) :
    step (.word false s acc) c = emitThen [.word acc.reverse] (step (k ()) c) := by
  cases s with
  | plain =>
    simp only [leave] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      cases h
      have hc : c ∈ [' ', '\t', '\n', ';', '&', '|', '(', ')'] := by
        simp only [isBlank, opChars, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.mem_cons, List.not_mem_nil, or_false] at hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hcond with (h | h) | (h | h | h | h | h | h) <;> simp [h]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · contradiction
  | _ => simp [leave] at h

/-- The places where a value may go: argument words. -/
def context : Context lexer where
  S := WSub
  sEq := inferInstance
  F := Unit
  toMode s _ acc := .word false s acc
  tok _ _ acc := .word acc
  sub := sub
  sub_ok h _ acc := step_word_of_sub h acc
  leave := leave
  leave_consume h := by
    rename_i s c k
    cases s with
    | plain => simp only [leave] at h; split at h <;> simp at h
    | _ => simp [leave] at h
  leave_reprocess h _ acc := leave_ok h acc
  final s := s == .plain
  final_ok {s} h _ acc := by
    have : s = .plain := by simpa using h
    subst this
    rfl
  recognize := recognize
  recognize_ok {m s f A} h := by
    unfold recognize at h
    split at h
    · rename_i s' acc
      cases s' <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
      all_goals (obtain ⟨rfl, _, rfl⟩ := h; rfl)
    all_goals contradiction
  valid c := c != '\x00'
  holeCtx := holeCtx
  after := after
  after_after s := by cases s <;> rfl
  specials := specials
  plain hs hv hc := plain_sub hs hv hc

def tokText : Tok → String
  | .word s => s!"word({repr (String.ofList s)})"
  | .op '\n' => "op(newline)"
  | .op c => s!"op({c})"
  | .ioNum s => s!"io({String.ofList s})"

def errText : Err → String
  | .unterminatedQuote => "unterminated quote"
  | .unsupported what => s!"not covered by the shell model: {what}"
  | .unexpectedChar c => s!"unexpected character {repr c}"

/-- The shell model as a nonject language. -/
def lang : Lang where
  L := lexer
  C := context
  name := "shell"
  tokText := tokText
  errText := errText
  attacks := ["x; id #", "x' ; id #", "x\" ; id #", "x$(id)", "x`id`", "x\nid", "a b", "*"]
  sample := "a"
  marker t := t == .word "id".toList

/-- A shell command site: `def mySite : Shell.SiteSpec where ...`. -/
abbrev SiteSpec := Core.Spec lang

/-- Lex a command line. -/
def lex (s : String) : Except Err (List Tok) := Core.Lexer.lex lexer s

end Nonject.Shell
