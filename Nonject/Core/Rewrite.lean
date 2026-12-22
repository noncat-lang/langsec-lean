/-!
# Rewriting a text before it is encoded

Some encoders replace several characters as a unit: `\r\n` as one line break. A codec
writes each character on its own and cannot say that. `rewrite` is the step before the
codec: `s.replace("\r\n", "\n")`, or `s.replaceAll("\r\n|\r", "\n")` with two rules.
-/

namespace Nonject.Core

/-- `rewriteFrom rules n v`: skip `n` characters of `v`, then rewrite the rest. -/
def rewriteFrom (rules : List (List Char × List Char)) : Nat → List Char → List Char
  | _, [] => []
  | n + 1, _ :: cs => rewriteFrom rules n cs
  | 0, c :: cs =>
    match rules.find? fun r => !r.1.isEmpty && r.1.isPrefixOf (c :: cs) with
    | some r => r.2 ++ rewriteFrom rules (r.1.length - 1) cs
    | none => c :: rewriteFrom rules 0 cs

/-- Replace texts, from left to right: where the first text of a rule `(a, b)` stands,
write `b` and go on after it. If several rules fit, the first one counts. What a rule
wrote is not looked at again. -/
def rewrite (rules : List (List Char × List Char)) (v : List Char) : List Char :=
  rewriteFrom rules 0 v

/-- The rewritten text holds only characters of the text and of the rules. -/
theorem mem_rewriteFrom {rules : List (List Char × List Char)} :
    ∀ {v : List Char} {n : Nat} {c : Char}, c ∈ rewriteFrom rules n v →
      c ∈ v ∨ ∃ r ∈ rules, c ∈ r.2
  | [], _, _, h => by simp [rewriteFrom] at h
  | x :: v, n + 1, c, h => by
    simp only [rewriteFrom] at h
    exact (mem_rewriteFrom h).imp_left (List.mem_cons_of_mem _)
  | x :: v, 0, c, h => by
    simp only [rewriteFrom] at h
    split at h
    · rename_i r hr
      rcases List.mem_append.mp h with h | h
      · exact .inr ⟨r, List.mem_of_find?_eq_some hr, h⟩
      · exact (mem_rewriteFrom h).imp_left (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · exact (mem_rewriteFrom h).imp_left (List.mem_cons_of_mem _)

end Nonject.Core
