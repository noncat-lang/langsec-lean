/-!
# Reading lists in the kernel

The verdicts are evaluated by the kernel (`decide +kernel`). It remembers every
intermediate term, so a function that takes many small steps costs memory. The functions
here are written for few steps, with the recursor itself; for each there is a theorem that
it is the usual function, which compiled code runs (`csimp`).

## A long table

`Array.getD` compares the index with the length and then walks to the entry. The kernel
does both one entry at a time, for each access again: a state of the HTML block (2246
states) took 0.1 s and 30 MB. `lookupD` splits the table into rows of 64 entries. The
kernel remembers the rows (they are the same term in every access) and walks only over
rows and inside one row. `lookupD_eq`: it is the same function; compiled code uses the
array.
-/

namespace Nonject.Core

/-- `l.getD q d`, by the recursor itself: the kernel needs far fewer steps than for a
definition by pattern matching. -/
noncomputable def nthD {α : Type} (d : α) (l : List α) : Nat → α :=
  l.rec (fun _ => d) fun a _ ih q => q.rec a fun q _ => ih q

theorem nthD_eq {α : Type} (d : α) : ∀ (l : List α) (q : Nat), nthD d l q = l.getD q d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, q + 1 => by
    show nthD d l q = _
    simp [nthD_eq d l q]

/-- The list in rows of 64, at most `n` of them. -/
def rows {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | n + 1, l => l.take 64 :: rows n (l.drop 64)

theorem rows_getD {α : Type} : ∀ (n : Nat) (l : List α) (i : Nat), l.length ≤ n →
    (rows n l).getD i [] = (l.drop (64 * i)).take 64
  | 0, l, i, h => by
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [rows, this]
  | n + 1, l, 0, _ => by simp [rows]
  | n + 1, l, i + 1, h => by
    have hl : (l.drop 64).length ≤ n := by simp; omega
    have := rows_getD n (l.drop 64) i hl
    simp only [rows, List.getD_cons_succ, this, List.drop_drop]
    congr 2
    omega

/-- `a.getD q d`, for the kernel. -/
noncomputable def lookupD {α : Type} (a : Array α) (q : Nat) (d : α) : α :=
  nthD d (nthD [] (rows a.toList.length a.toList) (q / 64)) (q % 64)

theorem lookupD_eq {α : Type} (a : Array α) (q : Nat) (d : α) : lookupD a q d = a.getD q d := by
  have h : q % 64 < 64 := Nat.mod_lt _ (by decide)
  have hq : 64 * (q / 64) + q % 64 = q := Nat.div_add_mod q 64
  simp only [lookupD, nthD_eq, rows_getD _ _ _ (Nat.le_refl _)]
  simp [List.getD_eq_getElem?_getD, h, List.getElem?_drop, hq]

/-- What compiled code runs for `lookupD`. -/
def lookupImpl {α : Type} (a : Array α) (q : Nat) (d : α) : α := a.getD q d

@[csimp] theorem lookupD_csimp : @lookupD = @lookupImpl := by
  funext α a q d
  exact lookupD_eq a q d

/-! ## A list of characters -/

/-- The characters as the bits of a number: bit `c.toNat` for each `c`. -/
noncomputable def charMask (cs : List Char) : Nat :=
  cs.rec 0 fun x _ ih => Nat.lor (Nat.pow 2 x.toNat) ih

/-- `cs.contains c`, for the kernel: one bit of `charMask cs`. The kernel computes with
numbers directly and remembers the mask, so only the first test walks through the list. -/
noncomputable def hasChar (cs : List Char) (c : Char) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (charMask cs) c.toNat) 1) 1

theorem testBit_charMask : ∀ (cs : List Char) (c : Char),
    (charMask cs).testBit c.toNat = cs.contains c
  | [], c => by simp [charMask]
  | x :: cs, c => by
    have step : charMask (x :: cs) = 2 ^ x.toNat ||| charMask cs := rfl
    rw [step, Nat.testBit_or, testBit_charMask cs c, Nat.testBit_two_pow, List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, Char.toNat_inj, eq_comm]

@[simp] theorem hasChar_eq (cs : List Char) (c : Char) : hasChar cs c = cs.contains c := by
  rw [← testBit_charMask, Nat.testBit_eq_decide_div_mod_eq]
  show Nat.beq ((charMask cs >>> c.toNat) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- What compiled code runs for `hasChar`. -/
def hasCharImpl (cs : List Char) (c : Char) : Bool := cs.contains c

@[csimp] theorem hasChar_csimp : @hasChar = @hasCharImpl := by
  funext cs c
  exact hasChar_eq cs c

end Nonject.Core
