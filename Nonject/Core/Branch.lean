import Nonject.Core.Context
import Nonject.Core.Regex
import Nonject.Core.Rewrite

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

Before the branches a guard may rewrite the value (`Guard.rewrite`: `\r\n` as `\n`).
What holds for every value holds for the rewritten one, so the check looks only at the
branches.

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

namespace Nonject.Core

open Nonject.Encoder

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
  /-- The table for the characters it lists; every other character outside ASCII as
  the escape `e.text c` (`uEscape` for `json.dumps` with `ensure_ascii=True`,
  `pctEscape` for URL encoders), read back as itself by a consumer that decodes such
  escapes (`Context.uesc`). -/
  | esc (e : Esc) (t : Table)
  deriving Repr, DecidableEq

namespace Codec

def id : Codec := .table ⟨[], []⟩

mutual
def apply : Codec → Char → List Char
  | .table t, c => t.apply c
  | .comp i o, c => o.encode (i.apply c)
  | .after k o, c => (k.apply c).flatMap o.read
  | .esc e t, c =>
    match lookupChar t.entries c with
    | some r => r
    | none => if 0x80 ≤ c.toNat then e.text c else [c]

/-- What the lexer is meant to read back for `c`. -/
def read : Codec → Char → List Char
  | .table t, c => t.readAs c
  | .comp i o, c => o.normalize (i.apply c)
  | .after k o, c => (k.read c).flatMap o.read
  | .esc _ t, c => t.readAs c
end

/-- The characters that are not written and read back as themselves. -/
def keys : Codec → List Char
  | .table t => t.entries.map Prod.fst ++ t.subst.map Prod.fst
  | .comp i o => i.keys ++ o.entries.map Prod.fst ++ o.subst.map Prod.fst
  | .after k o => k.keys ++ o.keys
  | .esc _ t => t.entries.map Prod.fst ++ t.subst.map Prod.fst

/-- Whether characters outside ASCII that are not keys may be written other than as
themselves (an escape: `esc`). -/
def hi : Codec → Bool
  | .table _ => false
  | .comp i _ => i.hi
  | .after k o => k.hi || hiRead o
  | .esc .. => true
where
  /-- Whether such characters may be read back other than as themselves. -/
  hiRead : Codec → Bool
    | .table _ => false
    | .comp i _ => i.hi
    | .after k o => hiRead k || hiRead o
    | .esc .. => false

/-- The escape with which a codec writes the characters outside ASCII that are not its
keys, if it writes them all so: `esc`, also seen through an outer layer that reads the
escape's characters and those characters back as themselves. -/
def escOf : Codec → Option Esc
  | .esc e _ => some e
  | .after k o =>
    match escOf k with
    | some e => if e.alphabet.all (fun x => decide (x ∉ o.keys)) && !hi.hiRead o then some e else none
    | none => none
  | _ => none

/-- The codec of `json.dumps` with `ensure_ascii=True`: `\\uXXXX` outside ASCII. -/
abbrev uescape (t : Table) : Codec := .esc .u t

/-- The codec of a URL encoder: `%XX` for each UTF-8 byte outside ASCII. -/
abbrev pescape (t : Table) : Codec := .esc .pct t

def encode (k : Codec) (v : List Char) : List Char := v.flatMap k.apply
def decodeAs (k : Codec) (v : List Char) : List Char := v.flatMap k.read

/-- Every character is read back as itself (checked on the keys; every other
character is, by `uniform`). -/
def lossless (k : Codec) : Bool := !hi.hiRead k && k.keys.all fun c => k.read c == [c]

theorem table_apply_of_not_mem {t : Table} {c : Char} (h : c ∉ t.entries.map Prod.fst) :
    t.apply c = [c] := by
  simp [Table.apply, lookupEntry_eq_none h]

/-- A character that is not a key is written and read back as itself, unless the codec
escapes characters outside ASCII and `c` is one (`hi`); it is read back as itself
unless such characters may be read back otherwise (`hi.hiRead`). -/
theorem uniform' : ∀ (k : Codec) {c : Char}, c ∉ k.keys →
    ((k.hi = false ∨ c.toNat < 0x80) → k.apply c = [c] ∧ k.read c = [c]) ∧
    ((hi.hiRead k = false ∨ c.toNat < 0x80) → k.read c = [c])
  | .table t, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have := table_apply_of_not_mem h.1
    have hr : read (.table t) c = [c] := by simp [read, Table.readAs_of_not_mem h.2]
    exact ⟨fun _ => ⟨this, hr⟩, fun _ => hr⟩
  | .comp i o, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have both : (i.hi = false ∨ c.toNat < 0x80) →
        apply (.comp i o) c = [c] ∧ read (.comp i o) c = [c] := fun hp => by
      have hi := ((uniform' i h.1.1).1 hp).1
      exact ⟨by simp [apply, hi, Table.encode, table_apply_of_not_mem h.1.2],
        by simp [read, hi, Table.normalize, Table.readAs_of_not_mem h.2]⟩
    exact ⟨fun hp => both hp, fun hp => (both hp).2⟩
  | .after k o, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have ik := uniform' k h.1
    have io := uniform' o h.2
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hp1 : k.hi = false ∨ c.toNat < 0x80 := by
        rcases hp with hp | hp
        · simp only [hi, Bool.or_eq_false_iff] at hp
          exact .inl hp.1
        · exact .inr hp
      have hp2 : hi.hiRead o = false ∨ c.toNat < 0x80 := by
        rcases hp with hp | hp
        · simp only [hi, Bool.or_eq_false_iff] at hp
          exact .inl hp.2
        · exact .inr hp
      have hk := ik.1 hp1
      have ho := io.2 hp2
      exact ⟨by simp [apply, hk.1, ho], by simp [read, hk.2, ho]⟩
    · have hp1 : hi.hiRead k = false ∨ c.toNat < 0x80 := by
        rcases hp with hp | hp
        · simp only [hi.hiRead, Bool.or_eq_false_iff] at hp
          exact .inl hp.1
        · exact .inr hp
      have hp2 : hi.hiRead o = false ∨ c.toNat < 0x80 := by
        rcases hp with hp | hp
        · simp only [hi.hiRead, Bool.or_eq_false_iff] at hp
          exact .inl hp.2
        · exact .inr hp
      simp [read, ik.2 hp1, io.2 hp2]
  | .esc e t, c, h => by
    simp only [keys, List.mem_append, not_or] at h
    have hr : read (.esc e t) c = [c] := by simp [read, Table.readAs_of_not_mem h.2]
    refine ⟨fun hp => ⟨?_, hr⟩, fun _ => hr⟩
    have hasc : c.toNat < 0x80 := by
      rcases hp with hp | hp
      · simp [hi] at hp
      · exact hp
    have : ¬ 0x80 ≤ c.toNat := by omega
    simp [apply, lookupEntry_eq_none h.1, this]

theorem uniform (k : Codec) {c : Char} (h : c ∉ k.keys) (hp : k.hi = false ∨ c.toNat < 0x80) :
    k.apply c = [c] ∧ k.read c = [c] :=
  (uniform' k h).1 hp

/-- `esc` writes a character outside ASCII that is not a key as its escape. -/
theorem esc_apply {e : Esc} {t : Table} {c : Char} (h : c ∉ (Codec.esc e t).keys)
    (hc : 0x80 ≤ c.toNat) : (Codec.esc e t).apply c = e.text c ∧ (Codec.esc e t).read c = [c] := by
  simp only [keys, List.mem_append, not_or] at h
  simp [apply, read, lookupEntry_eq_none h.1, hc, Table.readAs_of_not_mem h.2]

theorem flatMap_of_singleton {f : Char → List Char} :
    ∀ {l : List Char}, (∀ x ∈ l, f x = [x]) → l.flatMap f = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_of_singleton fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- A codec with an escape writes a character outside ASCII that is not a key as the
escape, and reads it back as itself. -/
theorem escOf_spec : ∀ {k : Codec} {e : Esc}, k.escOf = some e → ∀ {c : Char}, c ∉ k.keys →
    0x80 ≤ c.toNat → k.apply c = e.text c ∧ k.read c = [c]
  | .esc e' t, e, h, c, hk, hc => by
    simp only [escOf, Option.some.injEq] at h
    subst h
    exact esc_apply hk hc
  | .after k o, e, h, c, hk, hc => by
    simp only [escOf] at h
    split at h
    · rename_i e' he
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        simp only [keys, List.mem_append, not_or] at hk
        obtain ⟨happ, hread⟩ := escOf_spec he hk.1 hc
        have ho : ∀ x, x ∉ o.keys → o.read x = [x] := fun x hx => (uniform' o hx).2 (.inl hcond.2)
        refine ⟨?_, ?_⟩
        · simp only [apply, happ]
          exact flatMap_of_singleton fun x hx => ho x (hcond.1 x (e'.text_mem c x hx))
        · simp only [read, hread, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact ho c hk.2
      · contradiction
    · contradiction
  | .table _, _, h, _, _, _ => by simp [escOf] at h
  | .comp _ _, _, h, _, _, _ => by simp [escOf] at h

theorem read_of_lossless {k : Codec} (h : k.lossless = true) (c : Char) : k.read c = [c] := by
  simp only [lossless, Bool.and_eq_true, Bool.not_eq_true'] at h
  by_cases hc : c ∈ k.keys
  · have := List.all_eq_true.mp h.2 c hc
    simpa using this
  · exact (uniform' k hc).2 (.inl h.1)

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

/-- The ASCII characters, the usual representatives first. -/
def asciiPool : List Char := "qxzQXZ79~".toList ++ (List.range 0x80).map Char.ofNat

/-- An ASCII character not in `l`; `none` only if `l` holds them all. -/
def freshA (l : List Char) : Option Char := asciiPool.find? fun c => decide (c ∉ l ∧ c.toNat < 0x80)

/-- A character outside ASCII not in `l`. -/
def freshN (l : List Char) : Option Char := freshPool.find? fun c => decide (c ∉ l ∧ 0x80 ≤ c.toNat)

theorem freshA_spec {l : List Char} {x : Char} (h : freshA l = some x) :
    x ∉ l ∧ x.toNat < 0x80 := by
  unfold freshA at h
  simpa using List.find?_some h

theorem freshA_none {l : List Char} (h : freshA l = none) {c : Char} (hc : c.toNat < 0x80) :
    c ∈ l := by
  unfold freshA at h
  rw [List.find?_eq_none] at h
  have hmem : c ∈ asciiPool := by
    simp only [asciiPool, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨c.toNat, hc, Char.ofNat_toNat c⟩
  have := h c hmem
  simp only [decide_eq_true_eq, not_and] at this
  exact Decidable.byContradiction fun hn => this hn hc

theorem freshN_spec {l : List Char} {x : Char} (h : freshN l = some x) :
    x ∉ l ∧ 0x80 ≤ x.toNat := by
  unfold freshN at h
  simpa using List.find?_some h

/-- The characters to look at for the pair `(r, s)`. -/
def cands (k : Codec) (r : Regex) (s : C.S) : List Char :=
  r.firsts.eraseDups.flatMap CClass.chars ++ C.specials s ++ k.keys

/-- The same, in groups of characters with the same derivative. An expression can
mention hundreds of characters (the output alphabet of an encoder), but has only a few
different derivatives: comparing the expressions is what costs the kernel time and
memory, so each group computes its derivative once. -/
def candGroups (k : Codec) (r : Regex) (s : C.S) : List (List Bool × List Char) :=
  Regex.groups r.firsts.eraseDups (C.cands k r s)

/-- Whether `(r, s)` is in `P`, comparing the small sub-modes first. -/
def memP (P : List (Regex × C.S)) (r : Regex) (s : C.S) : Bool :=
  P.any fun x => decide (x.2 = s) && decide (x.1 = r)

theorem memP_iff {P : List (Regex × C.S)} {r : Regex} {s : C.S} :
    C.memP P r s = true ↔ (r, s) ∈ P := by
  simp only [memP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact hx
  · exact fun h => ⟨_, h, rfl, rfl⟩

/-- The sub-modes that `P` has for the expression `r`. -/
def statesOf (P : List (Regex × C.S)) (r : Regex) : List C.S :=
  P.filterMap fun x => if x.1 = r then some x.2 else none

theorem mem_statesOf {P : List (Regex × C.S)} {r : Regex} {s : C.S} (h : s ∈ C.statesOf P r) :
    (r, s) ∈ P := by
  simp only [statesOf, List.mem_filterMap] at h
  obtain ⟨x, hx, he⟩ := h
  split at he
  · rename_i hr
    simp only [Option.some.injEq] at he
    subst hr he
    exact hx
  · contradiction

/-- `c` is written as itself and is not special in `s`: from a place for a value it goes
to `after s`. -/
def isPlain (k : Codec) (s : C.S) (c : Char) : Bool :=
  !hasChar (C.specials s ++ k.keys) c && (!k.hi || Nat.blt c.toNat 0x80)

/-- Writing `c` from `s` is safe and leads to a sub-mode in `T`. A plain character
need not be run through the lexer. -/
def stepOk (k : Codec) (s : C.S) (T : List C.S) (c : Char) : Bool :=
  !C.valid c || if (C.holeCtx s && C.isPlain k s c) = true then decide (C.after s ∈ T) else
    match C.subRun s (k.apply c) with
    | some (s', out) => decide (out = (k.read c).reverse) && decide (s' ∈ T)
    | none => false

/-- Writing the characters of a group from `(r, s)` is safe and leads to pairs in `P`. -/
def groupOk (k : Codec) (P : List (Regex × C.S)) (r : Regex) (s : C.S) : List Char → Bool
  | [] => true
  | y :: cs => decide (r.deriv y = .empty) ||
      (y :: cs).all (C.stepOk k s (C.statesOf P (r.deriv y)))

/-- A character `y` that stands for the plain characters is safe from `(r, s)`. -/
def plainOk (P : List (Regex × C.S)) (r : Regex) (s : C.S) : Option Char → Bool
  | none => false
  | some y => decide (r.deriv y = .empty) || (C.holeCtx s && C.memP P (r.deriv y) (C.after s))

/-- The characters that are not candidates are safe from `(r, s)`: one representative
for them all, or, if the codec escapes characters outside ASCII, one for those inside
and one for those outside ASCII (read back through `Context.uesc`). -/
def freshOk (k : Codec) (P : List (Regex × C.S)) (r : Regex) (s : C.S) : Bool :=
  let cs := C.cands k r s
  if k.hi then
    (match freshA cs with
     | none => true
     | some y => C.plainOk P r s (some y)) &&
    match freshN cs with
    | none => false
    | some y => decide (r.deriv y = .empty) ||
        (match k.escOf.bind (C.uesc · s) with
          | some s' => C.memP P (r.deriv y) s'
          | none => false)
  else C.plainOk P r s (fresh cs)

/-- The pair `(r, s)` is safe, and all its successors are in `P`. -/
def nodeOk (k : Codec) (post : List Char) (P : List (Regex × C.S)) (x : Regex × C.S) : Bool :=
  let (r, s) := x
  (!r.nullable || match C.subRun s post with
    | some (_, out) => decide (out = [])
    | none => false) &&
  (C.candGroups k r s).all (fun g => C.groupOk k P r s g.2) &&
  C.freshOk k P r s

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
  let viaCands := (C.candGroups k r s).flatMap fun g => match g.2 with
    | [] => []
    | y :: _ =>
      if r.deriv y = .empty then [] else
        (g.2.filterMap fun c =>
          if !C.valid c then none
          else if C.holeCtx s && C.isPlain k s c then some (C.after s)
          else (C.subRun s (k.apply c)).map (·.1)).eraseDups.map (r.deriv y, ·)
  let plain (y : Option Char) := match y with
    | some y => if r.deriv y != .empty then [(r.deriv y, C.after s)] else []
    | none => []
  let viaFresh :=
    if k.hi then
      plain (freshA (C.cands k r s)) ++
      match freshN (C.cands k r s), k.escOf.bind (C.uesc · s) with
      | some y, some s' => if r.deriv y != .empty then [(r.deriv y, s')] else []
      | _, _ => []
    else plain (fresh (C.cands k r s))
  viaCands ++ viaFresh

/-- Breadth-first search for the reachable pairs, with a bound on the steps and one on
the successors it looks at (each is compared with the pairs seen so far). -/
def explore (k : Codec) : Nat → Nat → List (Regex × C.S) → List (Regex × C.S) → List (Regex × C.S)
  | 0, _, _, seen => seen
  | _ + 1, _, [], seen => seen
  | n + 1, b, x :: todo, seen =>
    if C.memP seen x.1 x.2 then explore k n b todo seen
    else
      let next := C.succs k x
      if b < next.length then seen ++ [x]
      else explore k n (b - next.length) (todo ++ next.filter fun y => !C.memP seen y.1 y.2) (seen ++ [x])

/-- Whether branch `b` is safe in sub-mode `s0`, and if so the sub-modes where it ends. -/
def branchCheck (b : Branch) (s0 : C.S) : Option (List C.S) :=
  match C.subRun s0 b.pre with
  | some (s1, []) =>
    let P := C.explore b.codec 4000 20000 [(b.cond, s1)] []
    if C.memP P b.cond s1 = true ∧ C.closedSet b.codec b.post P = true then some (C.endsOf b.post P)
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
      · obtain ⟨g, hg, hcg⟩ := Regex.groups_mem (ks := r.firsts.eraseDups) hcand
        have hok := List.all_eq_true.mp hall g hg
        obtain ⟨y, cs, hcs⟩ : ∃ y cs, g.2 = y :: cs := by
          cases h : g.2 with
          | nil => simp [h] at hcg
          | cons y cs => exact ⟨y, cs, rfl⟩
        have hd : r.deriv c = r.deriv y :=
          Regex.deriv_group hg hcg (by rw [hcs]; exact List.mem_cons_self ..)
        simp only [hcs, groupOk, ← hd, hne, decide_false, Bool.false_or] at hok
        have hok := List.all_eq_true.mp hok c (hcs ▸ hcg)
        simp only [stepOk, hc, Bool.not_true, Bool.false_or] at hok
        split at hok
        · rename_i hpl
          simp only [isPlain, hasChar_eq, Bool.and_eq_true, Bool.not_eq_true',
            List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or,
            Bool.or_eq_true, Nat.blt_eq] at hpl
          obtain ⟨hctx, ⟨hs, hk⟩, hhi⟩ := hpl
          obtain ⟨happ, hread⟩ := Codec.uniform k hk hhi
          refine ⟨C.after s, ?_, C.mem_statesOf (by simpa using hok)⟩
          rw [happ, hread]
          simp only [subRun, C.plain hctx hc hs, List.reverse_cons, List.reverse_nil,
            List.nil_append]
        · split at hok
          · rename_i s' out hsub
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            exact ⟨s', by rw [hsub, hok.1], C.mem_statesOf hok.2⟩
          · contradiction
      · have hcand' := hcand
        have ment : ∀ {x}, x ∉ r.firsts.eraseDups.flatMap CClass.chars →
            ∀ k ∈ r.firsts, x ∉ k.chars := fun h k hk hxk =>
          h (List.mem_flatMap.mpr ⟨k, List.mem_eraseDups.mpr hk, hxk⟩)
        simp only [cands, List.mem_append, not_or] at hcand
        obtain ⟨⟨hm, hs⟩, hk⟩ := hcand
        replace hm := ment hm
        -- A plain character, standing for `y`.
        have plainStep : ∀ y, y ∉ C.cands k r s → C.plainOk P r s (some y) = true →
            k.apply c = [c] → k.read c = [c] →
            ∃ s', C.subRun s (k.apply c) = some (s', (k.read c).reverse) ∧ (r.deriv c, s') ∈ P := by
          intro y hyn hpl happ hread
          simp only [cands, List.mem_append, not_or] at hyn
          have hdu : r.deriv c = r.deriv y := Regex.deriv_uniform hm (ment hyn.1.1)
          simp only [plainOk, ← hdu, hne, decide_false, Bool.false_or, Bool.and_eq_true,
            C.memP_iff] at hpl
          refine ⟨C.after s, ?_, hpl.2⟩
          rw [happ, hread]
          simp only [subRun, C.plain hpl.1 hc hs, List.reverse_cons, List.reverse_nil,
            List.nil_append]
        unfold freshOk at hfresh
        cases hhi : k.hi with
        | false =>
          simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hfresh
          obtain ⟨happ, hread⟩ := Codec.uniform k hk (.inl hhi)
          cases hy : fresh (C.cands k r s) with
          | none => simp [hy, plainOk] at hfresh
          | some y => exact plainStep y (fresh_not_mem hy) (hy ▸ hfresh) happ hread
        | true =>
          simp only [hhi, ↓reduceIte, Bool.and_eq_true] at hfresh
          by_cases hasc : c.toNat < 0x80
          · obtain ⟨happ, hread⟩ := Codec.uniform k hk (.inr hasc)
            cases hy : freshA (C.cands k r s) with
            | none => exact absurd (freshA_none hy hasc) hcand'
            | some y =>
              have h1 := hfresh.1
              simp only [hy] at h1
              exact plainStep y (freshA_spec hy).1 h1 happ hread
          · have hN := hfresh.2
            split at hN
            · contradiction
            · rename_i y hy
              have hyn := (freshN_spec hy).1
              simp only [cands, List.mem_append, not_or] at hyn
              have hdu : r.deriv c = r.deriv y := Regex.deriv_uniform hm (ment hyn.1.1)
              simp only [← hdu, hne, decide_false, Bool.false_or] at hN
              split at hN
              · rename_i s' hus
                rw [C.memP_iff] at hN
                cases hes : k.escOf with
                | none => simp [hes] at hus
                | some e =>
                  simp only [hes, Option.bind_some] at hus
                  obtain ⟨happ, hread⟩ := Codec.escOf_spec hes hk (by omega)
                  refine ⟨s', ?_, hN⟩
                  rw [happ, hread, Context.subRun_eq_runSub, C.uesc_ok hus c hc (by omega)]
                  rfl
              · contradiction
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
      obtain ⟨e, he, hrun⟩ := explore_sound hc.2 v b.cond s1 (C.memP_iff.mp hc.1) hv hacc
      refine ⟨e, he, ?_⟩
      unfold Branch.encode
      rw [List.append_assoc, subRun_append, hpre]
      simp only [Option.bind_some, hrun, Option.map_some, List.append_nil]
      rfl
    · contradiction
  · contradiction

end Context

end Nonject.Core

namespace Nonject.Fmt

open Nonject.Core Nonject.Encoder

/-- How a program treats a hole's value. -/
inductive Guard where
  /-- Branches, tried in order; a value that matches none is rejected. -/
  | branches (bs : List Branch)
  /-- No encoding, no validation. -/
  | raw
  /-- The value is rewritten first (`Core.rewrite`), then `g` treats the result: its
  conditions, its codecs and what is read back are about the rewritten value. For
  encoders that replace several characters as a unit, such as `\r\n`. The check covers
  every value of `g`, not only those that rewriting can give: a single character that
  must not stay belongs into the table of `g`. -/
  | rewrite (rules : List (List Char × List Char)) (g : Guard)
  deriving Repr, DecidableEq

namespace Guard

/-- The branches of a guard; `raw` is the identity on every value. -/
def bs : Guard → List Branch
  | .branches bs => bs
  | .raw => [{}]
  | .rewrite _ g => g.bs

/-- The value the branches see: rewritten, if the guard does that. -/
def norm : Guard → List Char → List Char
  | .rewrite rules g, v => g.norm (Core.rewrite rules v)
  | _, v => v

/-- The rules of the rewriting steps, in order. -/
def rules : Guard → List (List Char × List Char)
  | .rewrite rs g => rs ++ g.rules
  | _ => []

/-- Whether the guard rewrites the value first. -/
def rewrites : Guard → Bool
  | .rewrite .. => true
  | _ => false

/-- `rewrite` with strings: `replace [("\r\n", "\n")] g`. -/
def replace (rules : List (String × String)) (g : Guard) : Guard :=
  .rewrite (rules.map fun (a, b) => (a.toList, b.toList)) g

/-- A replacement table for every value. -/
def table (t : Table) : Guard := .branches [{ codec := .table t }]

/-- A validator for the values the expression matches. -/
def regex (r : Regex) : Guard := .branches [{ cond := r }]

/-- A validator for non-empty values made of the given characters. -/
def charset (allowed : List Char) : Guard := regex (Regex.plus (.cls (.oneOf allowed)))

/-- The branch that writes `v`, if any. -/
def branchFor (g : Guard) (v : List Char) : Option Branch :=
  g.bs.find? (·.cond.accepts (g.norm v))

def encode (g : Guard) (v : List Char) : List Char :=
  match g.branchFor v with
  | some b => b.encode (g.norm v)
  | none => v

def read (g : Guard) (v : List Char) : List Char :=
  match g.branchFor v with
  | some b => b.read (g.norm v)
  | none => v

variable {L : Lexer} (C : Context L)

/-- The values the program lets through. -/
def Accepts (g : Guard) (v : List Char) : Prop :=
  C.ValidValue v ∧ (g.branchFor v).isSome

/-- Rewriting writes only characters a value can hold. -/
def rulesValid (g : Guard) : Bool := g.rules.all fun r => r.2.all C.valid

/-- The sub-modes where the guard's text may end, if every branch is safe in `s0`. -/
def endsAt (g : Guard) (s0 : C.S) : Option (List C.S) :=
  if g.rulesValid C then
    g.bs.foldr (fun b acc => match C.branchCheck b s0, acc with
      | some E, some E' => some (E ++ E')
      | _, _ => none) (some [])
  else none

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

/-- The rewritten value is a value. -/
theorem valid_norm : ∀ {g : Guard} {v : List Char}, g.rulesValid C = true → C.ValidValue v →
    C.ValidValue (g.norm v)
  | .branches _, _, _, hv => hv
  | .raw, _, _, hv => hv
  | .rewrite rs g, v, h, hv => by
    simp only [rulesValid, rules, List.all_append, Bool.and_eq_true] at h
    refine valid_norm (g := g) h.2 fun c hc => ?_
    rcases mem_rewriteFrom hc with hc | ⟨r, hr, hc⟩
    · exact hv c hc
    · exact List.all_eq_true.mp (List.all_eq_true.mp h.1 r hr) c hc

/-- **The encoder statement (E)**: a guard whose branches all pass `branchCheck` in
`s0` is safe there. Every value it accepts, written from `s0`, keeps the lexer inside
the token, leaves its frame and the tokens before it unchanged, and adds exactly
`read v` to the content (the value itself, unless the guard rewrites it or a lossy table
replaces some characters). -/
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
    have hcond : b.cond.accepts (g.norm v) = true := by simpa using List.find?_some hfind
    unfold endsAt at h
    split at h
    case isFalse => contradiction
    rename_i hrules
    obtain ⟨Eb, hEb, hsub⟩ := endsAt_branch h b hmem
    obtain ⟨e, he, hrun⟩ := Context.branchCheck_sound hEb (g.norm v) (valid_norm hrules hv) hcond
    exact ⟨e, hsub e he, Context.run_of_subRun hrun T f acc⟩

/-! ## Nesting: a guard seen through an outer layer -/

/-- The branch, as an outer layer that reads back each character with `o` sees it. -/
def _root_.Nonject.Core.Branch.through (o : Codec) (b : Branch) : Branch :=
  { cond := b.cond, pre := o.decodeAs b.pre, codec := .after b.codec o,
    post := o.decodeAs b.post }

/-- The guard, as an outer layer that reads back each character with `o` sees it. -/
def through (o : Codec) : Guard → Guard
  | .rewrite rules g => .rewrite rules (g.through o)
  | g => .branches (g.bs.map (Branch.through o))

theorem bs_through (o : Codec) : ∀ g : Guard, (g.through o).bs = g.bs.map (Branch.through o)
  | .rewrite _ g => bs_through o g
  | .branches _ | .raw => rfl

theorem norm_through (o : Codec) : ∀ (g : Guard) (v : List Char), (g.through o).norm v = g.norm v
  | .rewrite rules g, v => norm_through o g (Core.rewrite rules v)
  | .branches _, _ | .raw, _ => rfl

/-- The codec all branches share, if they share one. -/
def sharedCodec? (g : Guard) : Option Codec :=
  match g.bs with
  | [] => none
  | b :: bs => if bs.all (·.codec == b.codec) then some b.codec else none

/-- How the guard's text is read back, as one codec for all values: the identity if
every branch is lossless, else the codec all branches share. None if the guard rewrites
the text first: that is no codec, a rule may fit across the inner site's holes. -/
def codec? (g : Guard) : Option Codec :=
  if g.rewrites then none else
  if g.bs.all (·.codec.lossless) then some .id else g.sharedCodec?

theorem branchFor_through (o : Codec) (g : Guard) (v : List Char) :
    (g.through o).branchFor v = (g.branchFor v).map (Branch.through o) := by
  simp only [branchFor, bs_through, norm_through, List.find?_map]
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
      Codec.encode_after, norm_through]

theorem accepts_through (o : Codec) (g : Guard) (C : Context L) (v : List Char) :
    (g.through o).Accepts C v ↔ g.Accepts C v := by
  simp [Accepts, branchFor_through]

theorem read_of_sharedCodec {g : Guard} {k : Codec} (h : g.sharedCodec? = some k) {v : List Char}
    (hv : (g.branchFor v).isSome) : g.read v = k.decodeAs (g.norm v) := by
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

theorem norm_of_not_rewrites {g : Guard} (h : ¬ g.rewrites = true) (v : List Char) :
    g.norm v = v := by
  cases g with
  | rewrite => simp [rewrites] at h
  | _ => rfl

theorem id_lossless : Codec.id.lossless = true := by decide

/-- The guard reads back what `codec?` reads. -/
theorem read_of_codec {g : Guard} {k : Codec} (h : g.codec? = some k) {v : List Char}
    (hv : (g.branchFor v).isSome) : g.read v = k.decodeAs v := by
  unfold codec? at h
  split at h
  · contradiction
  rename_i hrw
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
      simp only [Branch.read, Codec.decodeAs_of_lossless hl, Codec.decodeAs_of_lossless id_lossless,
        norm_of_not_rewrites hrw]
  · rw [read_of_sharedCodec h hv, norm_of_not_rewrites hrw]

end Guard

end Nonject.Fmt
