import Nonject.Core.Branch
import Nonject.Core.RegexLang

/-!
# The texts a guard writes

`Guard.outRegex g` matches every text `g` writes for a value it lets through
(`Guard.outRegex_accepts`): the branch's prefix and suffix around what its codec writes.
A codec without replacements (a validator) writes the value, which the branch's
condition matches; a codec with escapes (`Codec.esc`: URL encoders, `json.dumps` with
`ensure_ascii`) writes only its keys' replacements, the characters of the escape and
ASCII characters without an entry (`Codec.outChars`). For any other codec the
expression matches every text.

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

namespace Codec

/-- The characters the codec writes, if it writes only some: for `esc`, the
replacements of its entries, the escape's characters, and the ASCII characters it has
no entry for. -/
def outChars : Codec → Option (List Char)
  | .esc e t => some (t.entries.flatMap (·.2) ++ e.alphabet ++
      asciiChars.filter fun c => (lookupEntry t.entries c).isNone)
  | _ => none

theorem apply_mem_outChars : ∀ {k : Codec} {A : List Char}, k.outChars = some A →
    ∀ (c : Char), ∀ x ∈ k.apply c, x ∈ A
  | .esc e t, A, h, c, x, hx => by
    simp only [outChars, Option.some.injEq] at h
    subst h
    simp only [apply] at hx
    split at hx
    · rename_i r hr
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_flatMap.mpr ⟨(c, r), lookupEntry_mem hr, hx⟩
    · rename_i hr
      split at hx
      · exact List.mem_append_left _ (List.mem_append_right _ (Esc.text_mem e c x hx))
      · rename_i hlo
        simp only [List.mem_singleton] at hx
        subst hx
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨mem_asciiChars (by omega), ?_⟩)
        simp [hr]
  | .table _, _, h, _, _, _ => by simp [outChars] at h
  | .comp .., _, h, _, _, _ => by simp [outChars] at h
  | .after .., _, h, _, _, _ => by simp [outChars] at h

theorem encode_id (v : List Char) : Codec.id.encode v = v := by
  simp [encode, id, apply, Table.apply, lookupEntry]

/-- An expression for the texts the codec writes for values that `cond` matches. -/
def outRegex (k : Codec) (cond : Regex) : Regex :=
  if k = .id then cond else
  match k.outChars with
  | some A => .star (.cls (.oneOf A))
  | none => Regex.all

theorem outRegex_accepts (k : Codec) {cond : Regex} {v : List Char} (hv : cond.accepts v = true) :
    (k.outRegex cond).accepts (k.encode v) = true := by
  unfold outRegex
  split
  · subst_vars
    rw [encode_id]
    exact hv
  · split
    · rename_i A hA
      apply Regex.accepts_star_cls
      intro x hx
      simp only [encode, List.mem_flatMap] at hx
      obtain ⟨c, _, hxc⟩ := hx
      simpa [CClass.test] using apply_mem_outChars hA c x hxc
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
