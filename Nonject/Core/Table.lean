import Nonject.Core.Lookup

/-!
# Replacement tables

A `Table` maps some characters to replacement texts. Every other character is written
as itself. Most real-world escapers are tables: quote doubling, backslash escaping,
HTML entity escaping, `ls -b`.
-/

namespace Nonject.Encoder

/-- A replacement table: `(c, r)` means "write `c` as `r`". If a character has several
entries, the first one counts. Characters without an entry are written as themselves.

`subst` lists characters the encoder deliberately replaces rather than escapes:
`(c, d)` means the output is meant to be read back as the text `d`, not `c`: `" "` when
the OWASP Java Encoder writes a space for a control character, `[]` when an encoder drops
a character, `"ue"` when it writes `ue` for `ü`. Such an encoder loses information but
changes no structure. The generic checks (`Core.Context.tableCheckAt`)
then prove that the value is read back with these replacements made; the SQL checks
ignore `subst` and require every character to be read back as itself. -/
structure Table where
  entries : List (Char × List Char)
  subst : List (Char × List Char) := []
  deriving Repr, DecidableEq

/-- The first entry for `c`, if any. -/
def lookupEntry : List (Char × List Char) → Char → Option (List Char)
  | [], _ => none
  | (k, r) :: es, c => if k = c then some r else lookupEntry es c

theorem lookupEntry_eq_none {es : List (Char × List Char)} {c : Char}
    (h : c ∉ es.map Prod.fst) : lookupEntry es c = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨k, r⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : k ≠ c := fun hkc => h.1 hkc.symm
    simp only [lookupEntry, hk, ite_false]
    exact ih h.2

/-- `lookupEntry`, for the kernel (`Nonject/Core/Lookup.lean`). -/
noncomputable def lookupChar (es : List (Char × List Char)) (c : Char) : Option (List Char) :=
  es.rec none fun e _ ih => (Nat.beq e.1.toNat c.toNat).rec ih (some e.2)

@[simp] theorem lookupChar_eq : ∀ (es : List (Char × List Char)) (c : Char),
    lookupChar es c = lookupEntry es c
  | [], _ => rfl
  | (k, r) :: es, c => by
    have step : lookupChar ((k, r) :: es) c =
        (Nat.beq k.toNat c.toNat).rec (lookupChar es c) (some r) := rfl
    rw [step, lookupChar_eq es c, lookupEntry]
    by_cases h : k = c
    · subst h
      simp
    · have hn : Nat.beq k.toNat c.toNat = false :=
        Bool.eq_false_iff.mpr fun hb => h (Char.toNat_inj.mp (Nat.eq_of_beq_eq_true hb))
      rw [hn]
      simp [h]

@[csimp] theorem lookupChar_csimp : @lookupChar = @lookupEntry := by
  funext es c
  exact lookupChar_eq es c

namespace Table

/-- How `t` writes the character `c`. -/
def apply (t : Table) (c : Char) : List Char := (lookupChar t.entries c).getD [c]

/-- How `t` writes a value. -/
def encode (t : Table) (v : List Char) : List Char := v.flatMap t.apply

/-- Build a table from strings, for readability: `ofStrings [('\'', "''")]`. -/
def ofStrings (es : List (Char × String)) : Table := { entries := es.map fun (c, r) => (c, r.toList) }

/-- The character `c` is meant to be read back as: its `subst` entry, or `c`. -/
def readAs (t : Table) (c : Char) : List Char := ((t.subst.find? (·.1 == c)).map (·.2)).getD [c]

theorem readAs_of_not_mem {t : Table} {c : Char} (h : c ∉ t.subst.map Prod.fst) :
    t.readAs c = [c] := by
  have : t.subst.find? (·.1 == c) = none := by
    rw [List.find?_eq_none]
    intro x hx hxc
    exact h (List.mem_map.mpr ⟨x, hx, by simpa using hxc⟩)
  simp [readAs, this]

/-- The value as it is meant to be read back: `v` with the `subst` replacements made. -/
def normalize (t : Table) (v : List Char) : List Char := v.flatMap t.readAs

end Table

end Nonject.Encoder
