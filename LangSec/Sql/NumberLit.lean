import LangSec.Sql.Lexer

/-!
# Number literals

`NumSafe d accept` is the security property of a validator for a number context:
every value it accepts, read between two tokens, is lexed as exactly one number
literal whose text is the value, and the literal is complete (it does not end
in the middle of an exponent).

A signed value such as `-5` is not one token (`-` is an operator), so a validator
that accepts signs is not `NumSafe`. Put the sign in the template instead.
-/

namespace LangSec.Sql

/-- The number phases in which a literal can end. -/
def NumPhase.complete : NumPhase → Bool
  | .int | .frac | .expDigits => true
  | .expStart | .expSign => false

/-- The security property of a validator for a number context. -/
def NumSafe (d : Dialect) (accept : List Char → Bool) : Prop :=
  ∀ v, accept v = true → ∀ toks : List Token,
    ∃ p, p.complete = true ∧ run d ⟨toks, .start⟩ v = .ok ⟨toks, .num p v.reverse⟩

/-- A stronger validator is still safe: if `a` accepts only what `b` accepts, and `b` is
`NumSafe`, so is `a`. Use it to prove a custom validator safe by showing that it only
accepts what a proven one accepts. -/
theorem NumSafe.mono {d : Dialect} {a b : List Char → Bool}
    (hab : ∀ v, a v = true → b v = true) (hb : NumSafe d b) : NumSafe d a :=
  fun v hv => hb v (hab v hv)

/-- The ASCII digits. -/
def digitChars : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

theorem step_start_digit {d : Dialect} {c : Char} (hc : c ∈ digitChars) (toks : List Token) :
    step d ⟨toks, .start⟩ c = .ok ⟨toks, .num .int [c]⟩ := by
  simp only [digitChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  cases d <;> rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem step_int_digit {d : Dialect} {c : Char} (hc : c ∈ digitChars) (toks : List Token)
    (acc : List Char) :
    step d ⟨toks, .num .int acc⟩ c = .ok ⟨toks, .num .int (c :: acc)⟩ := by
  simp only [digitChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  cases d <;> rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem run_int_digits {d : Dialect} (toks : List Token) :
    ∀ (cs acc : List Char), (∀ c ∈ cs, c ∈ digitChars) →
    run d ⟨toks, .num .int acc⟩ cs = .ok ⟨toks, .num .int (cs.reverse ++ acc)⟩
  | [], acc, _ => rfl
  | c :: cs, acc, h => by
    have hc : c ∈ digitChars := h c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ∈ digitChars := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [run, step_int_digit hc]
    show run d ⟨toks, .num .int (c :: acc)⟩ cs = _
    rw [run_int_digits toks cs (c :: acc) hcs]
    simp

/-- A non-empty string of digits, read between two tokens, is one integer literal. -/
theorem run_start_digits {d : Dialect} (toks : List Token) {c : Char} {cs : List Char}
    (h : ∀ x ∈ c :: cs, x ∈ digitChars) :
    run d ⟨toks, .start⟩ (c :: cs) = .ok ⟨toks, .num .int (c :: cs).reverse⟩ := by
  have hc : c ∈ digitChars := h c (List.mem_cons_self ..)
  have hcs : ∀ x ∈ cs, x ∈ digitChars := fun x hx => h x (List.mem_cons_of_mem _ hx)
  simp only [run, step_start_digit hc]
  show run d ⟨toks, .num .int [c]⟩ cs = _
  rw [run_int_digits toks cs [c] hcs]
  simp

end LangSec.Sql
