import LangSec.Fmt.Template

/-!
# Format descriptions

A consumer's lexer, written as a table of states. Each state says, per character,
what the lexer does; the module builds the `Lexer`, the `Context` and the `Format`
from it and proves their obligations once, for every description.

* A state may have a **token open** (`kind = some k`): its content is collected, and the
  token `⟨k, content⟩` is emitted when the state closes. A state without a kind is
  between tokens.
* `Act.go toks out next`: emit the fixed tokens `toks`, add `out` to the content (the
  character itself, nothing, or decoded text such as `\n` for the escape `\n`), and go
  to `next`. The content goes along to `next`.
* `Act.close next`: emit the open token (none if the state has no kind), and handle the
  character again in `next` with empty content. Handling it again must not close once
  more.
* `Act.fail msg`: the consumer rejects the input.
* At the end of the input, a state closes its token and emits fixed tokens
  (`EndAct.close`), drops its content and emits fixed tokens (`EndAct.drop`), or
  fails.

A value may start in a state that has a kind, is marked `hole` (the default), and whose default
action (for the characters no rule names) is `go [] .keep s'` with the same default
in `s'`: those characters are plain content there. The token kinds are the states'
kinds: states with the same kind emit the same token for the same content.

The description has no stack: the lexers are finite-state transducers. The token
sequence is what the consumer's parser gets; the parser itself is not modelled (it is
a function of the tokens, so equal tokens give equal parse trees).
-/

namespace LangSec.Fmt.Desc

open LangSec.Core Lexer

structure Tok where
  kind : String
  text : List Char
  deriving Repr, DecidableEq

inductive Out where
  | keep
  | drop
  | lit (cs : List Char)
  deriving Repr, DecidableEq

inductive Act where
  | go (toks : List Tok) (out : Out) (next : Nat)
  | close (next : Nat)
  | fail (msg : String)
  deriving Repr, DecidableEq

inductive EndAct where
  | close (toks : List Tok)
  | drop (toks : List Tok)
  | fail (msg : String)
  deriving Repr, DecidableEq

structure StateD where
  name : String
  kind : Option String := none
  rules : List (List Char × Act) := []
  dflt : Act
  atEnd : EndAct := .close []
  hole : Bool := true
  deriving Repr

/-- A format description. -/
structure Desc where
  name : String
  states : List StateD
  init : Nat := 0
  /-- The characters a value can contain at all. -/
  valid : Char → Bool := fun _ => true
  /-- Values to try in counterexample search, besides those built from the specials. -/
  attacks : List String := []
  sample : String := "a"
  /-- Token kinds that show an injection; counterexamples with one are preferred. -/
  markers : List String := []
  /-- What the consumer's parser makes of the tokens (see `Format.normalize`). -/
  normalize : List Tok → List Tok := id
  /-- Token kinds whose content is read as another language: the kind, the language,
  and whether it is code (see `Format.nested`). -/
  nested : List (String × String × Bool) := []

namespace Desc

variable (D : Desc)

def dead : StateD :=
  { name := "dead", dflt := .fail "no such state", atEnd := .fail "no such state", hole := false }

def st (q : Nat) : StateD := D.states.getD q dead

def act (q : Nat) (c : Char) : Act :=
  match (D.st q).rules.find? (fun r => r.1.contains c) with
  | some r => r.2
  | none => (D.st q).dflt

structure Mode where
  q : Nat
  acc : List Char
  deriving Repr, DecidableEq

inductive Err where
  | unexpected (c : Char) (state msg : String)
  | atEnd (state msg : String)
  | twoCloses (state : String)
  deriving Repr, DecidableEq

def tokOf (q : Nat) (acc : List Char) : List Tok :=
  match (D.st q).kind with
  | some k => [⟨k, acc.reverse⟩]
  | none => []

/-- What a character adds to the content, reversed. -/
def outChars : Out → Char → List Char
  | .keep, c => [c]
  | .drop, _ => []
  | .lit cs, _ => cs.reverse

def step1 (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  match D.act m.q c with
  | .go toks out next => .ok (toks.reverse, ⟨next, outChars out c ++ m.acc⟩)
  | .close _ => .error (.twoCloses (D.st m.q).name)
  | .fail msg => .error (.unexpected c (D.st m.q).name msg)

def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  match D.act m.q c with
  | .close next => emitThen (D.tokOf m.q m.acc) (D.step1 ⟨next, []⟩ c)
  | _ => D.step1 m c

def finish (m : Mode) : Except Err (List Tok) :=
  match (D.st m.q).atEnd with
  | .close toks => .ok (toks.reverse ++ D.tokOf m.q m.acc)
  | .drop toks => .ok toks.reverse
  | .fail msg => .error (.atEnd (D.st m.q).name msg)

def lexer : Lexer where
  Tok := Tok
  Mode := Mode
  Err := Err
  tokEq := inferInstance
  init := ⟨D.init, []⟩
  step := D.step
  finish := D.finish

/-! ## The context -/

def sub (s : Nat) (c : Char) : Option (Nat × List Char) :=
  match D.act s c with
  | .go [] out next => some (next, outChars out c)
  | _ => none

def leave (s : Nat) (c : Char) : Option (Leave D.lexer Unit) :=
  match D.act s c with
  | .close next =>
    match D.act next c with
    | .close _ => none
    | _ => if (D.st s).kind.isSome then some (.reprocess fun _ => (⟨next, []⟩ : Mode)) else none
  | _ => none

def specials (s : Nat) : List Char := (D.st s).rules.flatMap (·.1)

def after (s : Nat) : Nat :=
  match (D.st s).dflt with
  | .go [] .keep s' => if (D.st s').dflt = .go [] .keep s' then s' else s
  | _ => s

def holeCtx (s : Nat) : Bool :=
  (D.st s).kind.isSome && (D.st s).hole && decide ((D.st s).dflt = .go [] .keep (D.after s))

def final (s : Nat) : Bool := (D.st s).kind.isSome && decide ((D.st s).atEnd = .close [])

def tok (s : Nat) (acc : List Char) : Tok := ⟨(D.st s).kind.getD "", acc⟩

theorem act_of_not_special {s : Nat} {c : Char} (h : c ∉ D.specials s) :
    D.act s c = (D.st s).dflt := by
  unfold act
  have : (D.st s).rules.find? (fun r => r.1.contains c) = none := by
    rw [List.find?_eq_none]
    intro r hr hc
    apply h
    simp only [specials, List.mem_flatMap]
    exact ⟨r, hr, by simpa using hc⟩
  rw [this]

theorem after_cases (s : Nat) :
    (∃ t, D.after s = t ∧ (D.st t).dflt = .go [] .keep t) ∨ D.after s = s := by
  unfold after
  split
  · split
    · exact .inl ⟨_, rfl, by assumption⟩
    · exact .inr rfl
  · exact .inr rfl

theorem after_after (s : Nat) : D.after (D.after s) = D.after s := by
  rcases D.after_cases s with ⟨t, ht, hd⟩ | h
  · rw [ht]
    unfold after
    rw [hd]
    simp [hd]
  · rw [h, h]

theorem tokOf_some {s : Nat} (h : (D.st s).kind.isSome = true) (acc : List Char) :
    D.tokOf s acc = [D.tok s acc.reverse] := by
  unfold tokOf tok
  cases hk : (D.st s).kind with
  | none => simp [hk] at h
  | some k => rfl

def context : Context D.lexer where
  S := Nat
  sEq := inferInstance
  F := Unit
  toMode s _ acc := (⟨s, acc⟩ : Mode)
  tok s _ acc := D.tok s acc
  sub := D.sub
  sub_ok {s c s' δ} h _ acc := by
    show D.step ⟨s, acc⟩ c = _
    unfold sub at h
    unfold step step1
    split at h
    · rename_i out next ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [ha]
      rfl
    · contradiction
  leave := D.leave
  leave_consume {s c k} h := by
    unfold leave at h
    split at h
    · split at h
      · contradiction
      · split at h <;> simp at h
    · contradiction
  leave_reprocess {s c k} h _ acc := by
    unfold leave at h
    split at h
    · rename_i next ha
      split at h
      · contradiction
      · rename_i hn
        split at h
        · rename_i hk
          simp only [Option.some.injEq] at h
          cases h
          show D.step ⟨s, acc⟩ c = emitThen [D.tok s acc.reverse] (D.step ⟨next, []⟩ c)
          have h2 : D.step ⟨next, []⟩ c = D.step1 ⟨next, []⟩ c := by
            unfold step
            split
            · rename_i n' hc
              exact absurd hc (hn n')
            · rfl
          rw [h2, ← D.tokOf_some hk]
          unfold step
          simp only [ha]
        · contradiction
    · contradiction
  final := D.final
  final_ok {s} h _ acc := by
    show D.finish ⟨s, acc⟩ = _
    unfold final at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold finish
    simp only [h.2, List.reverse_nil, List.nil_append]
    rw [D.tokOf_some h.1 acc]
    rfl
  recognize m := if D.holeCtx m.q then .ok (m.q, (), m.acc)
    else .error s!"state {(D.st m.q).name} is not a place for a value"
  recognize_ok {m s f A} h := by
    change (if D.holeCtx m.q then Except.ok (m.q, (), m.acc) else _) = _ at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rfl
    · contradiction
  valid := D.valid
  holeCtx := D.holeCtx
  after := D.after
  after_after := D.after_after
  specials := D.specials
  plain {s c} hs _ hc := by
    unfold holeCtx at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold sub
    rw [D.act_of_not_special hc, hs.2]
    rfl

instance : DecidableEq D.lexer.Mode := inferInstanceAs (DecidableEq Mode)
instance : DecidableEq D.context.F := inferInstanceAs (DecidableEq Unit)

def tokText (t : Tok) : String := s!"{t.kind}({repr (String.ofList t.text)})"

def errText : Err → String
  | .unexpected c st msg => s!"unexpected {repr c} in {st}: {msg}"
  | .atEnd st msg => s!"end of input in {st}: {msg}"
  | .twoCloses st => s!"the description closes twice in {st}"

/-- The characters some state treats specially, and the decoded text of the rules. -/
def specialChars : List Char :=
  (D.states.flatMap fun s => s.rules.flatMap (·.1)).eraseDups

/-- The format. -/
def format : Format where
  L := D.lexer
  C := D.context
  modeEq := inferInstance
  fEq := inferInstance
  K := Option String
  kEq := inferInstance
  key s := (D.st s).kind
  tok_key {s s'} h _ c := by
    show D.tok s c = D.tok s' c
    simp only [tok, h]
  finalF s _ := D.final s
  finalF_ok h acc := D.context.final_ok h () acc
  name := D.name
  tokText := tokText
  errText := errText
  sample := D.sample
  marker t := D.markers.contains (t : Tok).kind
  attackChars := D.specialChars
  attacks := D.attacks
  normalize := D.normalize
  shape t := (t : Tok).kind
  nested k := k.bind fun kind => (D.nested.find? (·.1 == kind)).map (·.2)

/-! ## Texts that cover the description (for tests; not trusted) -/

/-- The characters to try in state `q`: those its rules name, and one other. -/
def tryChars (q : Nat) : List Char :=
  let named := (D.st q).rules.flatMap (·.1)
  let other := ['a', 'b', 'Z', '0', '~', '#'].find? (fun c => !named.contains c)
  named ++ other.toList

/-- The state after character `c` in state `q`, if the lexer goes on. -/
def next? (q : Nat) (c : Char) : Option Nat :=
  match D.act q c with
  | .go _ _ n => some n
  | .close n =>
    match D.act n c with
    | .go _ _ n' => some n'
    | _ => none
  | .fail _ => none

/-- Breadth-first: a shortest text from `init` to each reachable state. -/
def pathsFrom (fuel : Nat) (todo : List (Nat × List Char)) (seen : List (Nat × List Char)) :
    List (Nat × List Char) :=
  match fuel, todo with
  | 0, _ => seen
  | _, [] => seen
  | n + 1, (q, p) :: rest =>
    if seen.any (·.1 == q) then pathsFrom n rest seen
    else
      let succ := (D.tryChars q).filterMap fun c => (D.next? q c).map fun q' => (q', p ++ [c])
      pathsFrom n (rest ++ succ) (seen ++ [(q, p)])

/-- Whether the input may end in `q`. -/
def endsOk (q : Nat) : Bool :=
  match (D.st q).atEnd with
  | .fail _ => false
  | _ => true

/-- A shortest text from `q` to a state where the input may end. -/
def completion (fuel : Nat) (todo : List (Nat × List Char)) (seen : List Nat) : Option (List Char) :=
  match fuel, todo with
  | 0, _ => none
  | _, [] => none
  | n + 1, (q, p) :: rest =>
    if D.endsOk q then some p
    else if seen.contains q then completion n rest seen
    else
      let succ := (D.tryChars q).filterMap fun c => (D.next? q c).map fun q' => (q', p ++ [c])
      completion n (rest ++ succ) (q :: seen)

/-- Texts that take every transition the description has from a reachable state, each
completed to an end where possible, and the same texts cut short. -/
def probeTexts : List (List Char) :=
  let paths := D.pathsFrom 2000 [(D.init, [])] []
  let full := paths.flatMap fun (q, p) => (D.tryChars q).map fun c =>
    let t := p ++ [c]
    match D.next? q c with
    | some q' => t ++ ((D.completion 200 [(q', [])] []).getD [])
    | none => t
  (full ++ full.map fun t => t.take (t.length - 1)).eraseDups

/-- Lex a string with the description. -/
def lex (s : String) : Except Err (List Tok) := Core.Lexer.lex D.lexer s

end Desc

end LangSec.Fmt.Desc
