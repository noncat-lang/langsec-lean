import Nonject.Core.Branch
import Nonject.Core.RegexLang

/-!
# The texts a guard writes

`Guard.outRegex g` matches every text `g` writes for a value it lets through
(`Guard.outRegex_accepts`): the branch's prefix and suffix around what its codec writes.
What the codec writes is the image of the branch's condition (`Codec.image`): the
condition, with each class replaced by what the codec writes for its characters. For
`[^\r\n]*` and a table that doubles `"` that is `([^\r\n"]|"")*`. A validator writes the
value itself, so its image is the condition.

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
    simp only [CClass.test, hasChar_eq, List.contains_iff_mem, List.mem_eraseDups, List.mem_flatMap]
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

/-- The escape of a character is one or more units. -/
theorem text_accepts (e : Esc) (c : Char) : (Regex.plus (unit e)).accepts (e.text c) = true := by
  cases e with
  | u =>
    simp only [Esc.text, uEscape, Regex.plus]
    split
    · rw [← List.append_nil (uEsc4 _)]
      exact Regex.accepts_seq_of _ (unit_uEsc4 _) rfl
    · refine Regex.accepts_seq_of _ (unit_uEsc4 _) ?_
      rw [← List.append_nil (uEsc4 _)]
      exact Regex.accepts_star_append (unit_uEsc4 _) rfl
  | pct =>
    simp only [Esc.text, pctEscape, Regex.plus]
    have hne : utf8Bytes c.toNat ≠ [] := by
      unfold utf8Bytes
      split
      · simp
      · split
        · simp
        · split <;> simp
    cases hb : utf8Bytes c.toNat with
    | nil => exact absurd hb hne
    | cons b bs =>
      rw [List.flatMap_cons]
      refine Regex.accepts_seq_of _ (unit_pctByte b) ?_
      rw [← List.append_nil (bs.flatMap pctByte)]
      exact Regex.accepts_star_flatMap rfl fun b _ => unit_pctByte b

/-- What the codec writes for those of its keys that `p` holds for. For a table read off
its entries (looking each key up is slow for the long tables of HTML). -/
def keyTexts (k : Codec) (p : Char → Bool) : List (List Char) :=
  match k with
  | .table t | .esc _ t =>
    (t.entries.filter (p ·.1)).map (·.2) ++ ((t.subst.map (·.1)).filter p).map k.apply
  | _ => (k.keys.filter p).map k.apply

theorem lookupEntry_of_mem_keys : ∀ {es : List (Char × List Char)} {c : Char}, c ∈ es.map (·.1) →
    ∃ r, lookupEntry es c = some r
  | (k, r) :: es, c, h => by
    simp only [lookupEntry]
    split
    · exact ⟨r, rfl⟩
    · rename_i hk
      simp only [List.map_cons, List.mem_cons] at h
      exact lookupEntry_of_mem_keys (h.resolve_left fun h => hk h.symm)

theorem mem_entryTexts {es : List (Char × List Char)} {p : Char → Bool} {c : Char} {r : List Char}
    (h : lookupEntry es c = some r) (hp : p c = true) : r ∈ (es.filter (p ·.1)).map (·.2) :=
  List.mem_map.mpr ⟨(c, r), List.mem_filter.mpr ⟨lookupEntry_mem h, hp⟩, rfl⟩

theorem mem_keyTexts {k : Codec} {p : Char → Bool} {c : Char} (hc : c ∈ k.keys) (hp : p c = true) :
    k.apply c ∈ k.keyTexts p := by
  cases k with
  | table t =>
    simp only [keys, List.mem_append] at hc
    refine List.mem_append.mpr (hc.imp (fun hc => ?_) fun hc => ?_)
    · obtain ⟨r, hr⟩ := lookupEntry_of_mem_keys hc
      simpa [apply, Table.apply, hr] using mem_entryTexts hr hp
    · exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, rfl⟩
  | esc e t =>
    simp only [keys, List.mem_append] at hc
    refine List.mem_append.mpr (hc.imp (fun hc => ?_) fun hc => ?_)
    · obtain ⟨r, hr⟩ := lookupEntry_of_mem_keys hc
      simpa [apply, hr] using mem_entryTexts hr hp
    · exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, rfl⟩
  | comp | after => exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, rfl⟩

/-- What the codec writes for one character of a class. For listed characters: their
texts. For all but some: the characters that are not keys, written as themselves, the
texts of the keys, and with an escape outside ASCII (`escOf`) the escapes. For a codec
that may write other characters in an unknown way: every text. `x` is the expression for
an escape. -/
def classWith (x : Esc → Regex) (k : Codec) : CClass → Regex
  | .oneOf cs => Regex.oneOfTexts (cs.map k.apply)
  | .noneOf cs =>
    let texts := Regex.oneOfTexts (k.keyTexts fun c => !hasChar cs c)
    if k.hi then
      match k.escOf with
      | some e => .mkAlt (.cls (.oneOf (asciiChars.filter fun c => !hasChar (cs ++ k.keys) c)))
          (.alt (x e) texts)
      | none => .all
    else .mkAlt (.cls (.noneOf (cs ++ k.keys))) texts

/-- What the codec writes for one character of a class. -/
def classImage (k : Codec) (cl : CClass) : Regex := k.classWith (fun e => .plus (unit e)) cl

theorem classImage_accepts (k : Codec) : ∀ {cl : CClass} {c : Char}, cl.test c = true →
    (k.classImage cl).accepts (k.apply c) = true
  | .oneOf cs, c, h => by
    simp only [CClass.test, hasChar_eq, List.contains_iff_mem] at h
    exact Regex.oneOfTexts_accepts (List.mem_map.mpr ⟨c, h, rfl⟩)
  | .noneOf cs, c, h => by
    simp only [CClass.test, hasChar_eq] at h
    have hcs : c ∉ cs := by simpa using h
    simp only [classImage, classWith]
    by_cases hc : c ∈ k.keys
    · have := Regex.oneOfTexts_accepts (mem_keyTexts (p := fun c => !hasChar cs c) hc (by simpa using h))
      split
      · split
        · rw [Regex.accepts_mkAlt, Regex.accepts_alt_right _ this, Bool.or_true]
        · exact Regex.accepts_all _
      · rw [Regex.accepts_mkAlt, this, Bool.or_true]
    · have hn : c ∉ cs ++ k.keys := by simp [hcs, hc]
      split
      · split
        · rename_i e he
          rw [Regex.accepts_mkAlt]
          by_cases hlo : c.toNat < 0x80
          · rw [(uniform k hc (.inr hlo)).1, Regex.accepts_cls, Bool.true_or]
            simp only [CClass.test, hasChar_eq, List.contains_iff_mem]
            exact List.mem_filter.mpr ⟨mem_asciiChars hlo, by simpa using hn⟩
          · rw [(escOf_spec he hc (by omega)).1, Regex.accepts_alt_left _ (text_accepts e c),
              Bool.or_true]
        · exact Regex.accepts_all _
      · rename_i hhi
        rw [(uniform k hc (.inl (by simpa using hhi))).1, Regex.accepts_mkAlt, Regex.accepts_cls,
          Bool.true_or]
        simpa [CClass.test] using hn

/-- In a repetition one unit of an escape is enough: the repetition matches the others.
The expression has far fewer derivatives than with `plus`. -/
theorem star_classImage (k : Codec) {cl : CClass} {w : List Char}
    (h : (Regex.star (k.classImage cl)).accepts w = true) :
    (Regex.star (k.classWith unit cl)).accepts w = true := by
  refine Regex.accepts_star_of (fun u hu => ?_) h
  cases cl with
  | oneOf cs => exact Regex.accepts_star_one hu
  | noneOf cs =>
    simp only [classImage, classWith] at hu ⊢
    split at hu
    · split at hu
      · rename_i hhi _ e he
        simp only [hhi, ite_true]
        rw [Regex.accepts_mkAlt, Regex.accepts_alt, Bool.or_eq_true, Bool.or_eq_true] at hu
        rcases hu with hu | hu | hu
        · exact Regex.accepts_star_one (by rw [Regex.accepts_mkAlt, hu, Bool.true_or])
        · obtain ⟨x, y, rfl, hx, hy⟩ := Regex.accepts_seq_split hu
          have one : ∀ (a b : Regex) (u : List Char), (unit e).accepts u = true →
              (Regex.star (.mkAlt a (.alt (unit e) b))).accepts u = true :=
            fun a b u hu => Regex.accepts_star_one (by
              rw [Regex.accepts_mkAlt, Regex.accepts_alt_left _ hu, Bool.or_true])
          exact Regex.accepts_star_star (one _ _ x hx) (Regex.accepts_star_of (one _ _) hy)
        · exact Regex.accepts_star_one (by
            rw [Regex.accepts_mkAlt, Regex.accepts_alt_right _ hu, Bool.or_true])
      · rename_i hhi _ he
        simp only [hhi, ite_true]
        exact Regex.accepts_star_one hu
    · rename_i hhi
      simp only [hhi]
      exact Regex.accepts_star_one hu

/-- A repetition of `a`; of every text: every text. -/
def starOf (a : Regex) : Regex := if a = .all then .all else .star a

theorem starOf_accepts {a : Regex} {w : List Char} (h : (Regex.star a).accepts w = true) :
    (starOf a).accepts w = true := by
  unfold starOf
  split
  · exact Regex.accepts_all _
  · exact h

/-- The texts the codec writes for the texts the expression matches. -/
def image (k : Codec) : Regex → Regex
  | .empty => .empty
  | .eps => .eps
  | .cls cl => k.classImage cl
  | .seq a b => .seq (k.image a) (k.image b)
  | .alt a b => .alt (k.image a) (k.image b)
  | .star (.cls cl) => starOf (k.classWith unit cl)
  | .star a => starOf (k.image a)

theorem encode_append (k : Codec) (u v : List Char) : k.encode (u ++ v) = k.encode u ++ k.encode v :=
  List.flatMap_append

/-- **The codec writes what the image matches**, for every value the expression matches. -/
theorem image_accepts (k : Codec) : ∀ {r : Regex} {v : List Char}, r.accepts v = true →
    (k.image r).accepts (k.encode v) = true
  | .empty, v, h => by simp [Regex.accepts_empty] at h
  | .eps, [], _ => rfl
  | .eps, c :: v, h => by simp [Regex.accepts_cons, Regex.deriv, Regex.accepts_empty] at h
  | .cls cl, v, h => by
    obtain ⟨c, rfl, hc⟩ := Regex.accepts_cls_split h
    simpa [encode, image] using k.classImage_accepts hc
  | .seq a b, v, h => by
    obtain ⟨u, w, rfl, hu, hw⟩ := Regex.accepts_seq_split h
    rw [encode_append]
    exact Regex.accepts_seq_of _ (image_accepts k hu) (image_accepts k hw)
  | .alt a b, v, h => by
    rw [Regex.accepts_alt, Bool.or_eq_true] at h
    exact h.elim (fun h => Regex.accepts_alt_left _ (image_accepts k h))
      fun h => Regex.accepts_alt_right _ (image_accepts k h)
  | .star a, v, h => by
    have : (Regex.star (k.image a)).accepts (k.encode v) = true := by
      refine Regex.accepts_star_induction (p := fun v => (Regex.star _).accepts (k.encode v) = true)
        rfl (fun u w hu hw => ?_) h
      rw [encode_append]
      exact Regex.accepts_star_append (image_accepts k hu) hw
    cases a with
    | cls cl => exact starOf_accepts (k.star_classImage this)
    | _ => exact starOf_accepts this

theorem encode_id (v : List Char) : Codec.id.encode v = v := by
  simp [encode, id, apply, Table.apply, lookupEntry]

/-- An expression for the texts the codec writes for values that `cond` matches. -/
def outRegex (k : Codec) (cond : Regex) : Regex :=
  if k = .id then cond else k.image cond

theorem outRegex_accepts (k : Codec) {cond : Regex} {v : List Char} (hv : cond.accepts v = true) :
    (k.outRegex cond).accepts (k.encode v) = true := by
  unfold outRegex
  split
  · subst_vars
    rw [encode_id]
    exact hv
  · exact k.image_accepts hv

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
