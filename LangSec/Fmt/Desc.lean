import LangSec.Fmt.Template
import Std.Data.HashSet
import Std.Data.HashMap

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
* `Act.push toks out ret next`: like `go`, and push the state `ret` on the stack.
* `Act.pop toks out onEmpty`: like `go`, to the state popped from the stack; with an
  empty stack, `onEmpty` instead.
* `Act.fail msg`: the consumer rejects the input.
* At the end of the input, a state closes its token and emits fixed tokens
  (`EndAct.close`), drops its content and emits fixed tokens (`EndAct.drop`), or
  fails.

A value may start in a state that has a kind, is marked `hole` (the default), and whose default
action (for the characters no rule names) is `go [] .keep s'` with the same default
in `s'`: those characters are plain content there. The token kinds are the states'
kinds: states with the same kind emit the same token for the same content.

The stack makes a description a deterministic pushdown transducer: nested comments,
brackets, JSON. It holds return states. It is the context's *frame*: a value cannot
change it (inside a token only `go` without tokens runs), so the proofs about holes
hold for any stack. The input may end only with an empty stack.

The token sequence is what the consumer's parser gets; the parser itself is not
modelled (it is a function of the tokens, so equal tokens give equal parse trees). With
the stack, a description can also check the parser's grammar, so that it rejects what
the consumer rejects.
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
  /-- The text `cs`, then the character itself (`\\c` kept as `\\c`). -/
  | prefixed (cs : List Char)
  /-- Nothing yet: the character goes into the escape buffer, which may hold at most
  `max` characters (more is an error). -/
  | buffer (max : Nat)
  /-- The escape ends with this character (which is dropped): the description's
  decoder number `dec` turns the buffer into text, or rejects it. The buffer is emptied. -/
  | flush (dec : Nat)
  /-- Like `flush`, but the character is the last one of the escape (`\u0041`). -/
  | flushWith (dec : Nat)
  deriving Repr, DecidableEq

inductive Act where
  | go (toks : List Tok) (out : Out) (next : Nat)
  | close (next : Nat)
  /-- Like `close`, but the content becomes a token of kind `kind` (none: dropped), and
  the fixed tokens `toks` follow it. A value cannot leave its token this way. -/
  | emit (kind : Option String) (toks : List Tok) (next : Nat)
  /-- Like `go`, and push `ret`. -/
  | push (toks : List Tok) (out : Out) (ret next : Nat)
  /-- Like `go`, to the state popped from the stack; `onEmpty` if the stack is empty. -/
  | pop (toks : List Tok) (out : Out) (onEmpty : Act)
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
  states : Array StateD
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
  /-- Token kinds that are code of the language itself (see `Format.code`). -/
  code : List String := []
  /-- Decoders of escape sequences, for `Out.flush`: the buffered characters in order,
  to the text they stand for (`"amp"` to `"&"`), or `none` if the consumer rejects them. -/
  decoders : List (List Char → Option (List Char)) := []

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
  /-- The escape sequence being read, reversed. -/
  buf : List Char := []
  /-- The stack of return states, top first. -/
  stk : List Nat := []
  deriving Repr, DecidableEq

inductive Err where
  | unexpected (c : Char) (state msg : String)
  | atEnd (state msg : String)
  | twoCloses (state : String)
  | unclosed (state : String)
  deriving Repr, DecidableEq

def tokOf (q : Nat) (acc : List Char) : List Tok :=
  match (D.st q).kind with
  | some k => [⟨k, acc.reverse⟩]
  | none => []

/-- What a character adds to the content (reversed), and the new escape buffer; `none`
if the escape is rejected. -/
def outStep : Out → Char → List Char → Option (List Char × List Char)
  | .keep, c, b => some ([c], b)
  | .drop, _, b => some ([], b)
  | .lit cs, _, b => some (cs.reverse, b)
  | .prefixed cs, c, b => some (c :: cs.reverse, b)
  | .buffer max, c, b => if b.length < max then some ([], c :: b) else none
  | .flush dec, _, b => ((D.decoders.getD dec fun _ => none) b.reverse).map fun t => (t.reverse, [])
  | .flushWith dec, c, b =>
    ((D.decoders.getD dec fun _ => none) (c :: b).reverse).map fun t => (t.reverse, [])

/-- Go on with `out` to `next` and stack `stk`, emitting `toks`. -/
def goTo (m : Mode) (c : Char) (toks : List Tok) (out : Out) (next : Nat) (stk : List Nat) :
    Except Err (List Tok × Mode) :=
  match D.outStep out c m.buf with
  | some (δ, b) => .ok (toks.reverse, ⟨next, δ ++ m.acc, b, stk⟩)
  | none => .error (.unexpected c (D.st m.q).name "an escape sequence the model does not cover")

/-- One action that does not close the open token. -/
def exec (m : Mode) (c : Char) : Act → Except Err (List Tok × Mode)
  | .go toks out next => D.goTo m c toks out next m.stk
  | .push toks out ret next => D.goTo m c toks out next (ret :: m.stk)
  | .pop toks out onEmpty =>
    match m.stk with
    | q :: rest => D.goTo m c toks out q rest
    | [] => exec m c onEmpty
  | .close _ | .emit .. => .error (.twoCloses (D.st m.q).name)
  | .fail msg => .error (.unexpected c (D.st m.q).name msg)

def step1 (m : Mode) (c : Char) : Except Err (List Tok × Mode) := D.exec m c (D.act m.q c)

def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  match D.act m.q c with
  | .close next => emitThen (D.tokOf m.q m.acc) (D.step1 ⟨next, [], [], m.stk⟩ c)
  | .emit k toks next =>
    emitThen (toks.reverse ++ (k.map fun k => [⟨k, m.acc.reverse⟩]).getD [])
      (D.step1 ⟨next, [], [], m.stk⟩ c)
  | _ => D.step1 m c

def finish (m : Mode) : Except Err (List Tok) :=
  if !m.stk.isEmpty then .error (.unclosed (D.st m.q).name) else
  match (D.st m.q).atEnd with
  | .close toks => .ok (toks.reverse ++ D.tokOf m.q m.acc)
  | .drop toks => .ok toks.reverse
  | .fail msg => .error (.atEnd (D.st m.q).name msg)

def lexer : Lexer where
  Tok := Tok
  Mode := Mode
  Err := Err
  tokEq := inferInstance
  init := ⟨D.init, [], [], []⟩
  step := D.step
  finish := D.finish

/-! ## The context -/

/-- A sub-mode: the state and the escape buffer. -/
abbrev S := Nat × List Char

def sub (s : S) (c : Char) : Option (S × List Char) :=
  match D.act s.1 c with
  | .go [] out next => (D.outStep out c s.2).map fun (δ, b) => ((next, b), δ)
  | _ => none

def leave (s : S) (c : Char) : Option (Leave D.lexer (List Nat)) :=
  match D.act s.1 c with
  | .close next =>
    match D.act next c with
    | .close _ | .emit .. => none
    | _ =>
      if (D.st s.1).kind.isSome then some (.reprocess fun f => (⟨next, [], [], f⟩ : Mode))
      else none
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
  S := S
  sEq := inferInstance
  F := List Nat
  toMode s f acc := (⟨s.1, acc, s.2, f⟩ : Mode)
  tok s _ acc := D.tok s.1 acc
  sub := D.sub
  sub_ok {s c s' δ} h _ acc := by
    show D.step ⟨s.1, acc, s.2, _⟩ c = _
    unfold sub at h
    unfold step step1 exec goTo
    split at h
    · rename_i out next ha
      cases ho : D.outStep out c s.2 with
      | none => simp [ho] at h
      | some r =>
        obtain ⟨δ', b⟩ := r
        simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ha, ho]
        rfl
    · contradiction
  leave := D.leave
  leave_consume {s c k} h := by
    unfold leave at h
    split at h
    · split at h
      · contradiction
      · contradiction
      · split at h <;> simp at h
    · contradiction
  leave_reprocess {s c k} h f acc := by
    unfold leave at h
    split at h
    · rename_i next ha
      split at h
      · contradiction
      · contradiction
      · rename_i hn hn'
        split at h
        · rename_i hk
          simp only [Option.some.injEq] at h
          cases h
          show D.step ⟨s.1, acc, s.2, f⟩ c = emitThen [D.tok s.1 acc.reverse] (D.step ⟨next, [], [], f⟩ c)
          have h2 : D.step ⟨next, [], [], f⟩ c = D.step1 ⟨next, [], [], f⟩ c := by
            unfold step
            split
            · rename_i n' hc
              exact absurd hc (hn n')
            · rename_i k' t' n' hc
              exact absurd hc (hn' k' t' n')
            · rfl
          rw [h2, ← D.tokOf_some hk]
          unfold step
          simp only [ha]
        · contradiction
    · contradiction
  -- The input may end only with an empty stack, which a context cannot promise for every
  -- frame; the format's `finalF` says it per frame.
  final _ := false
  final_ok h := by simp at h
  recognize m := if D.holeCtx m.q then .ok ((m.q, m.buf), m.stk, m.acc)
    else .error s!"state {(D.st m.q).name} is not a place for a value"
  recognize_ok {m s f A} h := by
    change (if D.holeCtx m.q then Except.ok ((m.q, m.buf), m.stk, m.acc) else _) = _ at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · contradiction
  valid := D.valid
  holeCtx s := D.holeCtx s.1
  after s := (D.after s.1, s.2)
  after_after s := by simp only [D.after_after]
  specials s := D.specials s.1
  plain {s c} hs _ hc := by
    unfold holeCtx at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold sub
    rw [D.act_of_not_special hc, hs.2]
    rfl

instance : DecidableEq D.lexer.Mode := inferInstanceAs (DecidableEq Mode)
instance : DecidableEq D.context.F := inferInstanceAs (DecidableEq (List Nat))

def tokText (t : Tok) : String := s!"{t.kind}({repr (String.ofList t.text)})"

def errText : Err → String
  | .unexpected c st msg => s!"unexpected {repr c} in {st}: {msg}"
  | .atEnd st msg => s!"end of input in {st}: {msg}"
  | .twoCloses st => s!"the description closes twice in {st}"
  | .unclosed st => s!"end of input in {st}: unclosed nesting"

/-- The characters some state treats specially, and the decoded text of the rules. -/
def specialChars : List Char :=
  (D.states.toList.flatMap fun s => s.rules.flatMap (·.1)).eraseDups

/-- The format. -/
def format : Format where
  L := D.lexer
  C := D.context
  modeEq := inferInstance
  fEq := inferInstance
  K := Option String
  kEq := inferInstance
  key s := (D.st s.1).kind
  tok_key {s s'} h _ c := by
    show D.tok s.1 c = D.tok s'.1 c
    simp only [tok, h]
  finalF s f := D.final s.1 && f.isEmpty
  finalF_ok {s f} h acc := by
    show D.finish ⟨s.1, acc, s.2, f⟩ = _
    simp only [final, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, he⟩, hf⟩ := h
    have hf : f = [] := List.isEmpty_iff.mp hf
    subst hf
    unfold finish
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he,
      List.reverse_nil, List.nil_append]
    rw [D.tokOf_some hk acc]
    rfl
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
  code k := k.any D.code.contains

/-! ## Texts that cover the description (for tests; not trusted) -/

/-- The list without repetitions, in order of first occurrence. -/
def _root_.LangSec.Fmt.Desc.dedup (xs : List (List Char)) : List (List Char) :=
  (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, x :: out))
    ((∅ : Std.HashSet (List Char)), [])).2.reverse

/-- The characters to try in state `q`: one for each different action its rules name,
and one the rules do not name. -/
def tryChars (q : Nat) : List Char :=
  let rules := (D.st q).rules
  let named := rules.flatMap (·.1)
  let reps := (rules.foldl (fun (acc : List (Act × Char)) r =>
    match r.1.find? fun c => (D.act q c) == r.2 with
    | some c => if acc.any (·.1 == r.2) then acc else acc ++ [(r.2, c)]
    | none => acc) []).map (·.2)
  let other := ['a', 'b', 'Z', '0', '~', '#', 'é'].find? (fun c => !named.contains c)
  reps ++ other.toList

/-- A configuration for the probe texts: a state and the stack. -/
abbrev Conf := Nat × List Nat

/-- The configuration after an action that does not close. -/
def execNext (stk : List Nat) : Act → Option Conf
  | .go _ _ n => some (n, stk)
  | .push _ _ r n => some (n, r :: stk)
  | .pop _ _ e =>
    match stk with
    | q :: rest => some (q, rest)
    | [] => execNext [] e
  | _ => none

/-- The configuration after character `c`, if the lexer goes on. -/
def next? (k : Conf) (c : Char) : Option Conf :=
  match D.act k.1 c with
  | .close n | .emit _ _ n => execNext k.2 (D.act n c)
  | a => execNext k.2 a

/-- How deep the probe texts nest. -/
def probeDepth : Nat := 3

/-- Breadth-first from the start: the reachable configurations (up to `probeDepth` on
the stack), each with a shortest text to it, and the transitions between them. -/
def explore : Array (Conf × List Char) × List (Nat × Char × Nat) := Id.run do
  let start : Conf := (D.init, [])
  let mut seen : Std.HashMap Conf Nat := ({} : Std.HashMap Conf Nat).insert start 0
  let mut confs : Array (Conf × List Char) := #[(start, [])]
  let mut edges : List (Nat × Char × Nat) := []
  let mut i := 0
  let limit := 4 * D.states.size + 64
  while i < confs.size do
    let (k, p) := confs[i]!
    if k.1 < D.states.size then
      for c in D.tryChars k.1 do
        match D.next? k c with
        | some k' =>
          if k'.2.length ≤ probeDepth && k'.1 < D.states.size then
            match seen[k']? with
            | some j => edges := (i, c, j) :: edges
            | none =>
              if confs.size < limit then
                seen := seen.insert k' confs.size
                edges := (i, c, confs.size) :: edges
                confs := confs.push (k', p ++ [c])
        | none => pure ()
    i := i + 1
  return (confs, edges.reverse)

/-- Whether the input may end in a configuration. -/
def endsOk (k : Conf) : Bool :=
  k.2.isEmpty &&
  match (D.st k.1).atEnd with
  | .fail _ => false
  | _ => true

/-- A short text from each explored configuration to one where the input may end. -/
def completions (confs : Array (Conf × List Char)) (edges : List (Nat × Char × Nat)) :
    Array (Option (List Char)) := Id.run do
  let mut best : Array (Option (List Char)) := confs.map fun (k, _) =>
    if D.endsOk k then some [] else none
  for _ in [0:confs.size + 1] do
    let mut changed := false
    for (i, c, j) in edges do
      if (best[i]?).join.isNone then
        match (best[j]?).join with
        | some t => best := best.set! i (some (c :: t)); changed := true
        | none => pure ()
    if !changed then break
  return best

/-- Texts that take every transition the description has from a reachable
configuration, each completed to an end where possible, and the same texts cut short. -/
def probeTexts : List (List Char) :=
  let (confs, edges) := D.explore
  let cs := D.completions confs edges
  let full := confs.toList.flatMap fun (k, p) =>
    if k.1 ≥ D.states.size then [] else
    (D.tryChars k.1).map fun c =>
      let t := p ++ [c]
      match D.next? k c with
      | some k' =>
        match confs.findIdx? (·.1 == k') with
        | some j => t ++ ((cs[j]?).join.getD [])
        | none => t
      | none => t
  dedup (full ++ full.map fun t => t.take (t.length - 1))

def lex (s : String) : Except Err (List Tok) := Core.Lexer.lex D.lexer s

end Desc

end LangSec.Fmt.Desc
