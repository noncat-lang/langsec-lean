import LangSecTest.Reference.Sql.NumberLit

/-!
# Validators for number contexts

In a number context (`WHERE id = <hole>`) escaping does not help: there is no
literal to stay inside. A validator accepts or rejects the value instead.

* `digits` accepts non-empty strings of ASCII digits. `digits_numSafe` proves it
  safe in both dialects.
* Any other validator is safe if it accepts only what `digits` accepts
  (`NumSafe.mono`); `digitsUpTo` is an example.
* `noValidator_unsafe` proves that a number context without a validator is not
  safe: `1 OR 1=1` is not one number token.
-/

namespace LangSec.Validator

open LangSec.Sql

/-- Accept non-empty strings of ASCII digits. -/
def digits (v : List Char) : Bool :=
  !v.isEmpty && v.all (fun c => decide (c ∈ digitChars))

/-- Accept non-empty strings of at most `n` ASCII digits. -/
def digitsUpTo (n : Nat) (v : List Char) : Bool :=
  decide (v.length ≤ n) && digits v

/-- Accept everything: a number context without a validator. -/
def acceptAll (_ : List Char) : Bool := true

theorem digits_numSafe (d : Dialect) : NumSafe d digits := by
  intro v hv toks
  match v, hv with
  | c :: cs, hv =>
    refine ⟨.int, rfl, ?_⟩
    apply run_start_digits
    simpa [digits, List.all_eq_true] using hv

theorem digitsUpTo_numSafe (d : Dialect) (n : Nat) : NumSafe d (digitsUpTo n) :=
  NumSafe.mono (fun v h => by simp [digitsUpTo] at h; simp [h.2]) (digits_numSafe d)

/-- A number context without a validator is not safe, in either dialect. -/
theorem noValidator_unsafe (d : Dialect) : ¬ NumSafe d acceptAll := by
  intro h
  obtain ⟨p, _, hr⟩ := h "1 OR 1=1".toList rfl []
  have hc : (match run d ⟨[], .start⟩ "1 OR 1=1".toList with
      | .ok s => s.toks.isEmpty
      | .error _ => false) = false := by
    cases d <;> decide
  rw [hr] at hc
  simp at hc

end LangSec.Validator
