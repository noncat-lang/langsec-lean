import Nonject.Core.Branch
import Nonject.Core.RegexLang

/-!
# The texts a guard writes

`Guard.outRegex g` matches every text `g` writes for a value it lets through
(`Guard.outRegex_accepts`): the branch's prefix and suffix around what its codec writes.
A codec without replacements (a validator) writes the value, which the branch's
condition matches; a table writes characters without an entry and replacements, a codec
with escapes (`Codec.esc`: URL encoders, `json.dumps` with `ensure_ascii`) its keys'
replacements, escapes and ASCII characters without an entry (`Codec.piece`). For any other
codec the expression matches every text.

For the outer layer of a nested site with no guard of its own (`Part.nest ... .raw`):
the outer layer then sees only texts the inner site can write (`Tmpl.textRegex`).
-/

namespace Nonject.Core

open Nonject.Encoder

/-- A text the expression matches, if it finds one: with `fill` in its repetitions of a
class (as much of `fill` as the class allows), the other side of an alternative if
there is one, for a class the first character of `fill` it allows (else of a few
ordinary characters, else of the class). For values in the counterexample search that a validator must
let through (the texts of a nested site); not trusted. -/
def Regex.witness (fill : List Char) : Regex → Option (List Char)
  | .empty => none
  | .eps => some []
  | .cls k => ((fill ++ "a0x-_./:%".toList ++ k.chars).find? k.test).map ([·])
  | .seq a b =>
    match witness fill a, witness fill b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .alt a b => (witness fill b).orElse fun _ => witness fill a
  | .star (.cls k) => some (fill.filter k.test)
  | .star a => some ((witness fill a).getD [])

/-- The ASCII characters. -/
def asciiChars : List Char := (List.range 128).map Char.ofNat

theorem mem_asciiChars {c : Char} (h : c.toNat < 128) : c ∈ asciiChars := by
  simp only [asciiChars, List.mem_map, List.mem_range]
  exact ⟨c.toNat, h, Char.ofNat_toNat c⟩

theorem lookupEntry_mem : ∀ {es : List (Char × List Char)} {c : Char} {r : List Char},
    lookupEntry es c = some r → (c, r) ∈ es
  | [], _, _, h => by simp [lookupEntry] at h
  | (k, r') :: es, c, r, h => by
    simp only [lookupEntry] at h
    split at h
    · rename_i hk
      subst hk
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupEntry_mem h)

namespace Regex

/-- An expression for texts of length `n`: at each position the characters the texts `rs`
have there. It matches more than `rs`, but stays small for long tables. -/
def columns : List (List Char) → Nat → Regex
  | _, 0 => .eps
  | rs, n + 1 => .seq (.cls (.oneOf (rs.flatMap (·.take 1)).eraseDups)) (columns (rs.map List.tail) n)

theorem columns_accepts : ∀ {r : List Char} {rs : List (List Char)}, r ∈ rs →
    (columns rs r.length).accepts r = true
  | [], _, _ => rfl
  | c :: r, rs, h => by
    simp only [columns, List.length_cons]
    refine accepts_seq_of (u := [c]) _ (accepts_cls ?_)
      (columns_accepts (List.mem_map.mpr ⟨c :: r, h, rfl⟩))
    simp only [CClass.test, List.contains_iff_mem, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨c :: r, h, by simp⟩

/-- An expression that matches the texts `rs`: `columns` for each length. -/
def oneOfTexts (rs : List (List Char)) : Regex :=
  ((rs.map List.length).eraseDups).foldr
    (fun n x => .alt (columns (rs.filter (·.length = n)) n) x) .empty

theorem foldr_alt_accepts {f : Nat → Regex} {w : List Char} :
    ∀ {ns : List Nat} {n : Nat}, n ∈ ns → (f n).accepts w = true →
      (ns.foldr (fun n x => Regex.alt (f n) x) Regex.empty).accepts w = true
  | m :: ns, n, hn, hw => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact accepts_alt_left _ hw
    · exact accepts_alt_right _ (foldr_alt_accepts hn hw)

theorem oneOfTexts_accepts {rs : List (List Char)} {r : List Char} (h : r ∈ rs) :
    (oneOfTexts rs).accepts r = true :=
  foldr_alt_accepts (f := fun n => columns (rs.filter (·.length = n)) n)
    (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, h, rfl⟩))
    (columns_accepts (List.mem_filter.mpr ⟨h, by simp⟩))

/-- A repetition matches texts one after the other that each match. -/
theorem accepts_star_flatMap {α : Type} {a : Regex} {f : α → List Char} {w : List Char}
    (hw : (Regex.star a).accepts w = true) :
    ∀ {xs : List α}, (∀ x ∈ xs, a.accepts (f x) = true) →
      (Regex.star a).accepts (xs.flatMap f ++ w) = true
  | [], _ => hw
  | x :: xs, h => by
    rw [List.flatMap_cons, List.append_assoc]
    exact accepts_star_append (h x (List.mem_cons_self ..))
      (accepts_star_flatMap hw fun y hy => h y (List.mem_cons_of_mem _ hy))

end Regex

namespace Codec

/-- One escape: `\uXXXX`, or `%XX`. An escaped character is one or more of them. -/
def unit : Esc → Regex
  | .u => .seq (.chr '\\') (.seq (.chr 'u') (hex hexLower 4))
  | .pct => .seq (.chr '%') (hex hexUpper 2)
where
  hex (ds : List Char) : Nat → Regex
    | 0 => .eps
    | n + 1 => .seq (.cls (.oneOf ds)) (hex ds n)

theorem accepts_chr (c : Char) : (Regex.chr c).accepts [c] = true :=
  Regex.accepts_cls (by simp [CClass.test])

theorem accepts_hex_cons {ds : List Char} {d : Char} {w : List Char} {n : Nat} (hd : d ∈ ds)
    (hw : (unit.hex ds n).accepts w = true) : (unit.hex ds (n + 1)).accepts (d :: w) = true :=
  Regex.accepts_seq_of (u := [d]) _ (Regex.accepts_cls (by simpa [CClass.test] using hd)) hw

theorem unit_uEsc4 (n : Nat) : (unit .u).accepts (uEsc4 n) = true := by
  simp only [uEsc4, hex4, unit]
  refine Regex.accepts_seq_of (u := ['\\']) _ (accepts_chr _) ?_
  refine Regex.accepts_seq_of (u := ['u']) _ (accepts_chr _) ?_
  exact accepts_hex_cons (hexDigitLower_mem' _) (accepts_hex_cons (hexDigitLower_mem' _)
    (accepts_hex_cons (hexDigitLower_mem' _) (accepts_hex_cons (hexDigitLower_mem' _) rfl)))

theorem unit_pctByte (b : Nat) : (unit .pct).accepts (pctByte b) = true := by
  simp only [pctByte, unit]
  refine Regex.accepts_seq_of (u := ['%']) _ (accepts_chr _) ?_
  exact accepts_hex_cons (hexDigitUpper_mem' _) (accepts_hex_cons (hexDigitUpper_mem' _) rfl)

/-- The escape of a character, before a text that matches. -/
theorem text_accepts (e : Esc) (c : Char) {a : Regex} {w : List Char}
    (ha : ∀ {u}, (unit e).accepts u = true → a.accepts u = true)
    (hw : (Regex.star a).accepts w = true) : (Regex.star a).accepts (e.text c ++ w) = true := by
  cases e with
  | u =>
    simp only [Esc.text, uEscape]
    split
    · exact Regex.accepts_star_append (ha (unit_uEsc4 _)) hw
    · rw [List.append_assoc]
      exact Regex.accepts_star_append (ha (unit_uEsc4 _))
        (Regex.accepts_star_append (ha (unit_uEsc4 _)) hw)
  | pct =>
    simp only [Esc.text, pctEscape]
    exact Regex.accepts_star_flatMap hw fun b _ => ha (unit_pctByte b)

/-- What the codec writes for one character, or a part of it: an expression whose
repetitions match every text it writes. For a table: a character without an entry, or a
replacement; with escapes: an ASCII character without an entry, a replacement, or an
escape. -/
def piece : Codec → Option Regex
  | .table t => some (.alt (.cls (.noneOf (t.entries.map (·.1)))) (Regex.oneOfTexts (t.entries.map (·.2))))
  | .esc e t => some (.alt (.cls (.oneOf (asciiChars.filter fun c => (lookupEntry t.entries c).isNone)))
      (.alt (unit e) (Regex.oneOfTexts (t.entries.map (·.2)))))
  | _ => none

theorem piece_apply : ∀ {k : Codec} {a : Regex}, k.piece = some a → ∀ (c : Char) {w : List Char},
    (Regex.star a).accepts w = true → (Regex.star a).accepts (k.apply c ++ w) = true
  | .table t, a, h, c, w, hw => by
    simp only [piece, Option.some.injEq] at h
    subst h
    simp only [apply, Table.apply]
    cases hr : lookupEntry t.entries c with
    | some r =>
      exact Regex.accepts_star_append (Regex.accepts_alt_right _
        (Regex.oneOfTexts_accepts (List.mem_map.mpr ⟨(c, r), lookupEntry_mem hr, rfl⟩))) hw
    | none =>
      refine Regex.accepts_star_append (u := [c]) (Regex.accepts_alt_left _ (Regex.accepts_cls ?_)) hw
      simp only [CClass.test, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact lookupEntry_none hr
  | .esc e t, a, h, c, w, hw => by
    simp only [piece, Option.some.injEq] at h
    subst h
    simp only [apply]
    split
    · rename_i r hr
      exact Regex.accepts_star_append (Regex.accepts_alt_right _ (Regex.accepts_alt_right _
        (Regex.oneOfTexts_accepts (List.mem_map.mpr ⟨(c, r), lookupEntry_mem hr, rfl⟩)))) hw
    · rename_i hr
      split
      · exact text_accepts e c (fun hu => Regex.accepts_alt_right _ (Regex.accepts_alt_left _ hu)) hw
      · rename_i hlo
        refine Regex.accepts_star_append (u := [c]) (Regex.accepts_alt_left _ (Regex.accepts_cls ?_)) hw
        simp only [CClass.test, List.contains_iff_mem]
        exact List.mem_filter.mpr ⟨mem_asciiChars (by omega), by simp [hr]⟩
  | .comp .., _, h, _, _, _ => by simp [piece] at h
  | .after .., _, h, _, _, _ => by simp [piece] at h
where
  lookupEntry_none : ∀ {es : List (Char × List Char)} {c : Char}, lookupEntry es c = none →
      c ∉ es.map (·.1)
    | [], _, _ => by simp
    | (k, r) :: es, c, h => by
      simp only [lookupEntry] at h
      split at h
      · contradiction
      · rename_i hk
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun h => hk h.symm, lookupEntry_none h⟩

theorem encode_id (v : List Char) : Codec.id.encode v = v := by
  simp [encode, id, apply, Table.apply, lookupEntry]

/-- An expression for the texts the codec writes for values that `cond` matches. -/
def outRegex (k : Codec) (cond : Regex) : Regex :=
  if k = .id then cond else
  match k.piece with
  | some a => .star a
  | none => Regex.all

theorem outRegex_accepts (k : Codec) {cond : Regex} {v : List Char} (hv : cond.accepts v = true) :
    (k.outRegex cond).accepts (k.encode v) = true := by
  unfold outRegex
  split
  · subst_vars
    rw [encode_id]
    exact hv
  · split
    · rename_i a ha
      clear hv
      induction v with
      | nil => rfl
      | cons c v ih =>
        simp only [encode, List.flatMap_cons]
        exact piece_apply ha c ih
    · exact Regex.accepts_all _

end Codec

/-- An expression for the texts the branch writes. -/
def Branch.outRegex (b : Branch) : Regex :=
  .seq (Regex.lit b.pre) (.seq (b.codec.outRegex b.cond) (Regex.lit b.post))

theorem Branch.outRegex_accepts (b : Branch) {v : List Char} (hv : b.cond.accepts v = true) :
    b.outRegex.accepts (b.encode v) = true := by
  unfold outRegex Branch.encode
  rw [List.append_assoc]
  exact Regex.accepts_seq_of _ (Regex.accepts_lit _)
    (Regex.accepts_seq_of _ (b.codec.outRegex_accepts hv) (Regex.accepts_lit _))

end Nonject.Core

namespace Nonject.Fmt

open Nonject.Core

namespace Guard

/-- An expression for the texts the guard writes. -/
def outRegex (g : Guard) : Regex := g.bs.foldr (fun b r => .alt b.outRegex r) .empty

theorem foldr_accepts : ∀ {bs : List Branch} {b : Branch} {w : List Char}, b ∈ bs →
    b.outRegex.accepts w = true →
    (bs.foldr (fun b r => Regex.alt b.outRegex r) Regex.empty).accepts w = true
  | b' :: bs, b, w, hb, hw => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Regex.accepts_alt_left _ hw
    · exact Regex.accepts_alt_right _ (foldr_accepts hb hw)

/-- A value the guard lets through, made from `v`: `v`, or else a text that the
condition of one of its branches matches, with `v` in its repetitions. -/
def fitValue (g : Guard) (v : List Char) : List Char :=
  if (g.branchFor v).isSome then v else
  ((g.bs.filterMap fun b => b.cond.witness v).find? fun w => (g.branchFor w).isSome).getD v

/-- **The guard writes what `outRegex` matches**, for every value it lets through. -/
theorem outRegex_accepts (g : Guard) {v : List Char} (hv : (g.branchFor v).isSome) :
    g.outRegex.accepts (g.encode v) = true := by
  unfold encode
  cases hb : g.branchFor v with
  | none => simp [hb] at hv
  | some b =>
    simp only
    unfold branchFor at hb
    exact foldr_accepts (List.mem_of_find?_eq_some hb)
      (b.outRegex_accepts (by simpa using List.find?_some hb))

end Guard

end Nonject.Fmt
