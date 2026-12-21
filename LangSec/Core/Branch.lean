import LangSec.Core.Context
import LangSec.Core.Regex

/-!
# Guards: guarded alternatives and regular validators

A guard says how a program treats a hole's value. Here it is a list of
**branches**: a value that matches the branch's condition (a `Regex`) is written as
`pre ++ codec(value) ++ post`. The first matching branch counts; a value that matches
no branch is rejected. This one form covers

* replacement tables (one branch, condition `.*`),
* validators (identity codec, the condition is the set of accepted values: a regular
  language, `[0-9]{1,9}`),
* encoders that choose the spelling by the value (`shlex.quote`, CSV with minimal
  quoting): one branch per spelling,
* no guard at all (`Guard.raw`: identity, condition `.*`).

A `Codec` writes each character independently: a table, or two tables composed for
nested languages (`Codec.comp`). `Codec.read c` is what the lexer is meant to read
back for `c`.

## The check

`branchCheck C b s0` decides whether branch `b` is safe in sub-mode `s0`: for every
valid value `v` that matches the condition, the text `pre ++ codec(v) ++ post` stays
inside the token and adds exactly `read v` to its content. It returns the sub-modes in
which the text may end (`ends`): different spellings may leave the lexer in
different states of the same token.

The check explores the pairs (derivative of the condition, sub-mode) reachable from
the start, and then verifies that the set it found is *closed*
(`closedSet`). Only the verification is trusted (`branchCheck_sound`). Per pair it
looks at finitely many characters: those the condition mentions, those special in
the sub-mode, and those the codec has entries for. Every other character has the
same derivative (`Regex.deriv_uniform`), is written as itself, and is plain in the
sub-mode, so one representative (`fresh`) stands for all of them.
-/

namespace LangSec.Core

open LangSec.Encoder

/-- How each character of a value is written. -/
inductive Codec where
  /-- A replacement table. -/
  | table (t : Table)
  /-- The inner codec's output, written again with the outer table. -/
  | comp (inner : Codec) (outer : Table)
  /-- The codec `k`, seen through an outer layer: the text `k` writes, as the outer
  layer's reader returns it (each character read back by `outer`). For the inner
  site of a nested token whose outer guard is not lossless. -/
  | after (k : Codec) (outer : Codec)
  deriving Repr, DecidableEq

namespace Codec

def id : Codec := .table ⟨[], []⟩

mutual
def apply : Codec → Char → List Char
  | .table t, c => t.apply c
  | .comp i o, c => o.encode (i.apply c)
  | .after k o, c => (k.apply c).flatMap o.read

/-- What the lexer is meant to read back for `c`. -/
def read : Codec → Char → List Char
  | .table t, c => [t.readAs c]
  | .comp i o, c => o.normalize (i.apply c)
  | .after k o, c => (k.read c).flatMap o.read
end

/-- The characters that are not written and read back as themselves. -/
def keys : Codec → List Char
  | .table t => t.entries.map Prod.fst ++ t.subst.map Prod.fst
  | .comp i o => i.keys ++ o.entries.map Prod.fst ++ o.subst.map Prod.fst
  | .after k o => k.keys ++ o.keys

def encode (k : Codec) (v : List Char) : List Char := v.flatMap k.apply
def decodeAs (k : Codec) (v : List Char) : List Char := v.flatMap k.read

/-- Every character is read back as itself (checked on the keys; every other
character is, by `uniform`). -/
def lossless (k : Codec) : Bool := k.keys.all fun c => k.read c == [c]

theorem table_apply_of_not_mem {t : Table} {c : Char} (h : c ∉ t.entries.map Prod.fst) :
    t.apply c = [c] := by
  simp [Table.apply, lookupEntry_eq_none h]

theorem uniform : ∀ (k : Codec) {c : Char}, c ∉ k.keys → k.apply c = [c] ∧ k.read c = [c]
  | .table t, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    exact ⟨table_apply_of_not_mem h.1, by simp [read, Table.readAs_of_not_mem h.2]⟩
  | .comp i o, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have hi := (uniform i h.1.1).1
    refine ⟨?_, ?_⟩
    · simp [apply, hi, Table.encode, table_apply_of_not_mem h.1.2]
    · simp [read, hi, Table.normalize, Table.readAs_of_not_mem h.2]
  | .after k o, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have hk := uniform k h.1
    have ho := (uniform o h.2).2
    exact ⟨by simp [apply, hk.1, ho], by simp [read, hk.2, ho]⟩

theorem read_of_lossless {k : Codec} (h : k.lossless = true) (c : Char) : k.read c = [c] := by
  by_cases hc : c ∈ k.keys
  · have := List.all_eq_true.mp h c hc
    simpa using this
  · exact (uniform k hc).2

theorem decodeAs_of_lossless {k : Codec} (h : k.lossless = true) (v : List Char) :
    k.decodeAs v = v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    simp only [decodeAs, List.flatMap_cons, read_of_lossless h] at ih ⊢
    rw [ih]
    rfl

/-- Seen through `o`, `k` writes what `k` writes, read back by `o`. -/
theorem encode_after (k o : Codec) (v : List Char) :
    (Codec.after k o).encode v = o.decodeAs (k.encode v) := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    simp only [encode, decodeAs, List.flatMap_cons, apply, List.flatMap_append] at ih ⊢
    rw [ih]

end Codec

/-- One way of writing a value. -/
structure Branch where
  /-- The values this branch writes. -/
  cond : Regex := Regex.all
  pre : List Char := []
  codec : Codec := .id
  post : List Char := []
  deriving Repr, DecidableEq

namespace Branch

def encode (b : Branch) (v : List Char) : List Char := b.pre ++ b.codec.encode v ++ b.post

/-- The content the value is meant to add to its token. -/
def read (b : Branch) (v : List Char) : List Char := b.codec.decodeAs v

end Branch

namespace Context

variable {L : Lexer} (C : Context L)

theorem subRun_append : ∀ (s : C.S) (a b : List Char),
    C.subRun s (a ++ b) = (C.subRun s a).bind fun p =>
      (C.subRun p.1 b).map fun q => (q.1, q.2 ++ p.2)
  | s, [], b => by
    simp only [List.nil_append, subRun, Option.bind_some]
    cases C.subRun s b <;> simp
  | s, c :: a, b => by
    simp only [List.cons_append, subRun]
    cases C.sub s c with
    | none => rfl
    | some r =>
      obtain ⟨s', δ⟩ := r
      simp only
      rw [subRun_append s' a b]
      cases h : C.subRun s' a with
      | none => simp
      | some p =>
        obtain ⟨s'', o⟩ := p
        simp only [Option.bind_some]
        cases C.subRun s'' b <;> simp

/-- Characters that stand for "any other character" in the checks. -/
def freshPool : List Char := "qxzQXZ79~\u00e9\u0436\u3041\u4e00".toList

/-- A character not in `l`. -/
def fresh (l : List Char) : Option Char := freshPool.find? (· ∉ l)

theorem fresh_not_mem {l : List Char} {x : Char} (h : fresh l = some x) : x ∉ l := by
  unfold fresh at h
  have := List.find?_some h
  simpa using this

/-- The characters to look at for the pair `(r, s)`. -/
def cands (k : Codec) (r : Regex) (s : C.S) : List Char :=
  r.mentioned ++ C.specials s ++ k.keys

/-- Writing `c` from `(r, s)` is safe and leads to a pair in `P`. -/
def stepOk (k : Codec) (P : List (Regex × C.S)) (r : Regex) (s : C.S) (c : Char) : Bool :=
  !C.valid c || decide (r.deriv c = .empty) ||
    match C.subRun s (k.apply c) with
    | some (s', out) => decide (out = (k.read c).reverse) && decide ((r.deriv c, s') ∈ P)
    | none => false

/-- The pair `(r, s)` is safe, and all its successors are in `P`. -/
def nodeOk (k : Codec) (post : List Char) (P : List (Regex × C.S)) (x : Regex × C.S) : Bool :=
  let (r, s) := x
  (!r.nullable || match C.subRun s post with
    | some (_, out) => decide (out = [])
    | none => false) &&
  (C.cands k r s).all (C.stepOk k P r s) &&
  match fresh (C.cands k r s) with
  | none => false
  | some y => decide (r.deriv y = .empty) ||
      (C.holeCtx s && decide ((r.deriv y, C.after s) ∈ P))

/-- Every pair of `P` is safe and has its successors in `P`. -/
def closedSet (k : Codec) (post : List Char) (P : List (Regex × C.S)) : Bool :=
  P.all (C.nodeOk k post P)

/-- The sub-modes in which the text can end, from the pairs whose condition is complete. -/
def endsOf (post : List Char) (P : List (Regex × C.S)) : List C.S :=
  P.filterMap fun (r, s) =>
    if r.nullable then
      match C.subRun s post with
      | some (e, []) => some e
      | _ => none
    else none

/-- The successors of a pair (not trusted: `closedSet` checks the result). -/
def succs (k : Codec) (x : Regex × C.S) : List (Regex × C.S) :=
  let (r, s) := x
  let viaCands := (C.cands k r s).filterMap fun c =>
    if C.valid c && r.deriv c != .empty then
      (C.subRun s (k.apply c)).map fun (s', _) => (r.deriv c, s')
    else none
  let viaFresh := match fresh (C.cands k r s) with
    | some y => if r.deriv y != .empty then [(r.deriv y, C.after s)] else []
    | none => []
  viaCands ++ viaFresh

/-- Breadth-first search for the reachable pairs, with a bound on their number. -/
def explore (k : Codec) : Nat → List (Regex × C.S) → List (Regex × C.S) → List (Regex × C.S)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, x :: todo, seen =>
    if x ∈ seen then explore k n todo seen
    else explore k n (todo ++ C.succs k x) (seen ++ [x])

/-- Whether branch `b` is safe in sub-mode `s0`, and if so the sub-modes where it ends. -/
def branchCheck (b : Branch) (s0 : C.S) : Option (List C.S) :=
  match C.subRun s0 b.pre with
  | some (s1, []) =>
    let P := C.explore b.codec 4000 [(b.cond, s1)] []
    if (b.cond, s1) ∈ P ∧ C.closedSet b.codec b.post P = true then some (C.endsOf b.post P)
    else none
  | _ => none

variable {C}

theorem explore_sound {k : Codec} {post : List Char} {P : List (Regex × C.S)}
    (hP : C.closedSet k post P = true) :
    ∀ (v : List Char) (r : Regex) (s : C.S), (r, s) ∈ P → C.ValidValue v → r.accepts v = true →
    ∃ e ∈ C.endsOf post P, C.subRun s (k.encode v ++ post) = some (e, (k.decodeAs v).reverse) := by
  intro v
  induction v with
  | nil =>
    intro r s hmem _ hacc
    have hnode := List.all_eq_true.mp hP (r, s) hmem
    simp only [nodeOk, Bool.and_eq_true] at hnode
    have hnull : r.nullable = true := hacc
    have h1 := hnode.1.1
    simp only [hnull, Bool.not_true, Bool.false_or] at h1
    split at h1
    · rename_i e out hpost
      simp only [decide_eq_true_eq] at h1
      subst h1
      refine ⟨e, ?_, ?_⟩
      · simp only [endsOf, List.mem_filterMap]
        exact ⟨(r, s), hmem, by simp [hnull, hpost]⟩
      · simp [Codec.encode, Codec.decodeAs, hpost]
    · contradiction
  | cons c v ih =>
    intro r s hmem hv hacc
    have hc : C.valid c = true := hv c (List.mem_cons_self ..)
    have hrest : C.ValidValue v := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hacc' : (r.deriv c).accepts v = true := hacc
    have hne : r.deriv c ≠ .empty := by
      intro he; rw [he, Regex.accepts_empty] at hacc'; contradiction
    have hnode := List.all_eq_true.mp hP (r, s) hmem
    simp only [nodeOk, Bool.and_eq_true] at hnode
    obtain ⟨⟨_, hall⟩, hfresh⟩ := hnode
    -- One step: the pair after writing `c`.
    have step : ∃ s', C.subRun s (k.apply c) = some (s', (k.read c).reverse) ∧
        (r.deriv c, s') ∈ P := by
      by_cases hcand : c ∈ C.cands k r s
      · have hok := List.all_eq_true.mp hall c hcand
        simp only [stepOk, hc, Bool.not_true, Bool.false_or, hne, decide_false] at hok
        split at hok
        · rename_i s' out hsub
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨s', by rw [hsub, hok.1], hok.2⟩
        · contradiction
      · simp only [cands, List.mem_append, not_or] at hcand
        obtain ⟨⟨hm, hs⟩, hk⟩ := hcand
        obtain ⟨happ, hread⟩ := Codec.uniform k hk
        split at hfresh
        · contradiction
        · rename_i y hy
          have hyn := fresh_not_mem hy
          simp only [cands, List.mem_append, not_or] at hyn
          have hdu : r.deriv c = r.deriv y := Regex.deriv_uniform r hm hyn.1.1
          rw [← hdu] at hfresh
          simp only [hne, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
            at hfresh
          refine ⟨C.after s, ?_, hfresh.2⟩
          rw [happ, hread]
          simp only [subRun, C.plain hfresh.1 hc hs, List.reverse_cons, List.reverse_nil,
            List.nil_append]
    obtain ⟨s', hsub, hmem'⟩ := step
    obtain ⟨e, he, hrun⟩ := ih (r.deriv c) s' hmem' hrest hacc'
    refine ⟨e, he, ?_⟩
    have : k.encode (c :: v) ++ post = k.apply c ++ (k.encode v ++ post) := by
      simp [Codec.encode]
    rw [this, subRun_append, hsub]
    simp only [Option.bind_some, hrun, Option.map_some]
    simp [Codec.decodeAs]

/-- **A branch that passes `branchCheck` is safe**: every valid value matching its
condition adds exactly `read v` to the content and ends in one of the returned
sub-modes. -/
theorem branchCheck_sound {b : Branch} {s0 : C.S} {E : List C.S}
    (h : C.branchCheck b s0 = some E) :
    ∀ v, C.ValidValue v → b.cond.accepts v = true →
    ∃ e ∈ E, C.subRun s0 (b.encode v) = some (e, (b.read v).reverse) := by
  intro v hv hacc
  unfold branchCheck at h
  split at h
  · rename_i s1 hpre
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨e, he, hrun⟩ := explore_sound hc.2 v b.cond s1 hc.1 hv hacc
      refine ⟨e, he, ?_⟩
      unfold Branch.encode
      rw [List.append_assoc, subRun_append, hpre]
      simp only [Option.bind_some, hrun, Option.map_some, List.append_nil]
      rfl
    · contradiction
  · contradiction

end Context

end LangSec.Core

namespace LangSec.Fmt

open LangSec.Core LangSec.Encoder

/-- How a program treats a hole's value. -/
inductive Guard where
  /-- Branches, tried in order; a value that matches none is rejected. -/
  | branches (bs : List Branch)
  /-- No encoding, no validation. -/
  | raw
  deriving Repr, DecidableEq

namespace Guard

/-- The branches of a guard; `raw` is the identity on every value. -/
def bs : Guard → List Branch
  | .branches bs => bs
  | .raw => [{}]

/-- A replacement table for every value. -/
def table (t : Table) : Guard := .branches [{ codec := .table t }]

/-- A validator for the values the expression matches. -/
def regex (r : Regex) : Guard := .branches [{ cond := r }]

/-- A validator for non-empty values made of the given characters. -/
def charset (allowed : List Char) : Guard := regex (Regex.plus (.cls (.oneOf allowed)))

/-- The branch that writes `v`, if any. -/
def branchFor (g : Guard) (v : List Char) : Option Branch := g.bs.find? (·.cond.accepts v)

def encode (g : Guard) (v : List Char) : List Char :=
  match g.branchFor v with
  | some b => b.encode v
  | none => v

def read (g : Guard) (v : List Char) : List Char :=
  match g.branchFor v with
  | some b => b.read v
  | none => v

variable {L : Lexer} (C : Context L)

/-- The values the program lets through. -/
def Accepts (g : Guard) (v : List Char) : Prop :=
  C.ValidValue v ∧ (g.branchFor v).isSome

/-- The sub-modes where the guard's text may end, if every branch is safe in `s0`. -/
def endsAt (g : Guard) (s0 : C.S) : Option (List C.S) :=
  g.bs.foldr (fun b acc => match C.branchCheck b s0, acc with
    | some E, some E' => some (E ++ E')
    | _, _ => none) (some [])

/-- The first branch that is not safe in `s0`. -/
def unsafeBranch (g : Guard) (s0 : C.S) : Option Branch :=
  g.bs.find? fun b => (C.branchCheck b s0).isNone

variable {C}

theorem endsAt_branch : ∀ {bs : List Branch} {s0 : C.S} {E : List C.S},
    bs.foldr (fun b acc => match C.branchCheck b s0, acc with
      | some E, some E' => some (E ++ E')
      | _, _ => none) (some []) = some E →
    ∀ b ∈ bs, ∃ Eb, C.branchCheck b s0 = some Eb ∧ ∀ e ∈ Eb, e ∈ E
  | [], _, _, _, b, hb => by simp at hb
  | b' :: bs, s0, E, h, b, hb => by
    simp only [List.foldr_cons] at h
    split at h
    · rename_i Eb E' hb' hrest
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨Eb, hb', fun e he => List.mem_append_left _ he⟩
      · obtain ⟨Ec, hc, hsub⟩ := endsAt_branch hrest b hb
        exact ⟨Ec, hc, fun e he => List.mem_append_right _ (hsub e he)⟩
    · contradiction

/-- **The encoder statement (E)**: a guard whose branches all pass `branchCheck` in
`s0` is safe there. Every value it accepts, written from `s0`, keeps the lexer inside
the token, leaves its frame and the tokens before it unchanged, and adds exactly
`read v` to the content (the value itself, unless a lossy table replaces some
characters). -/
theorem endsAt_sound {g : Guard} {s0 : C.S} {E : List C.S} (h : g.endsAt C s0 = some E) :
    ∀ v, g.Accepts C v → ∀ (T : List L.Tok) (f : C.F) (acc : List Char),
    ∃ e ∈ E, Lexer.run L ⟨T, C.toMode s0 f acc⟩ (g.encode v) =
      .ok ⟨T, C.toMode e f ((g.read v).reverse ++ acc)⟩ := by
  intro v ⟨hv, hb⟩ T f acc
  unfold encode read
  cases hfind : g.branchFor v with
  | none => simp [hfind] at hb
  | some b =>
    simp only
    have hmem : b ∈ g.bs := List.mem_of_find?_eq_some hfind
    have hcond : b.cond.accepts v = true := by simpa using List.find?_some hfind
    obtain ⟨Eb, hEb, hsub⟩ := endsAt_branch h b hmem
    obtain ⟨e, he, hrun⟩ := Context.branchCheck_sound hEb v hv hcond
    exact ⟨e, hsub e he, Context.run_of_subRun hrun T f acc⟩

/-! ## Nesting: a guard seen through an outer layer -/

/-- The branch, as an outer layer that reads back each character with `o` sees it. -/
def _root_.LangSec.Core.Branch.through (o : Codec) (b : Branch) : Branch :=
  { cond := b.cond, pre := o.decodeAs b.pre, codec := .after b.codec o,
    post := o.decodeAs b.post }

/-- The guard, as an outer layer that reads back each character with `o` sees it. -/
def through (o : Codec) (g : Guard) : Guard := .branches (g.bs.map (Branch.through o))

/-- The codec all branches share, if they share one. -/
def sharedCodec? (g : Guard) : Option Codec :=
  match g.bs with
  | [] => none
  | b :: bs => if bs.all (·.codec == b.codec) then some b.codec else none

/-- How the guard's text is read back, as one codec for all values: the identity if
every branch is lossless, else the codec all branches share. -/
def codec? (g : Guard) : Option Codec :=
  if g.bs.all (·.codec.lossless) then some .id else g.sharedCodec?

theorem branchFor_through (o : Codec) (g : Guard) (v : List Char) :
    (g.through o).branchFor v = (g.branchFor v).map (Branch.through o) := by
  simp only [branchFor, through, bs, List.find?_map]
  rfl

theorem decodeAs_append (o : Codec) (a b : List Char) :
    o.decodeAs (a ++ b) = o.decodeAs a ++ o.decodeAs b := by
  simp [Codec.decodeAs]

theorem encode_through (o : Codec) (g : Guard) {v : List Char} (h : (g.branchFor v).isSome) :
    (g.through o).encode v = o.decodeAs (g.encode v) := by
  unfold encode
  rw [branchFor_through]
  cases hb : g.branchFor v with
  | none => simp [hb] at h
  | some b =>
    simp only [Option.map_some, Branch.encode, Branch.through, decodeAs_append,
      Codec.encode_after]

theorem accepts_through (o : Codec) (g : Guard) (C : Context L) (v : List Char) :
    (g.through o).Accepts C v ↔ g.Accepts C v := by
  simp [Accepts, branchFor_through]

theorem read_of_sharedCodec {g : Guard} {k : Codec} (h : g.sharedCodec? = some k) {v : List Char}
    (hv : (g.branchFor v).isSome) : g.read v = k.decodeAs v := by
  unfold read
  cases hb : g.branchFor v with
  | none => simp [hb] at hv
  | some b =>
    simp only [Branch.read]
    have hmem : b ∈ g.bs := List.mem_of_find?_eq_some hb
    unfold sharedCodec? at h
    split at h
    · contradiction
    · rename_i b0 bs hbs
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        rw [hbs] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · rfl
        · have := List.all_eq_true.mp hall b hmem
          simp only [beq_iff_eq] at this
          rw [this]
      · contradiction

theorem id_lossless : Codec.id.lossless = true := by decide

/-- The guard reads back what `codec?` reads. -/
theorem read_of_codec {g : Guard} {k : Codec} (h : g.codec? = some k) {v : List Char}
    (hv : (g.branchFor v).isSome) : g.read v = k.decodeAs v := by
  unfold codec? at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    unfold read
    cases hb : g.branchFor v with
    | none => simp [hb] at hv
    | some b =>
      have hmem : b ∈ g.bs := List.mem_of_find?_eq_some hb
      have hl := List.all_eq_true.mp hall b hmem
      simp only [Branch.read, Codec.decodeAs_of_lossless hl, Codec.decodeAs_of_lossless id_lossless]
  · exact read_of_sharedCodec h hv

end Guard

end LangSec.Fmt
