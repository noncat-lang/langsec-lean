import LangSec.Sql.Lexer

/-!
# Inside a string literal

`strStep` is the part of the lexer `step` that runs while the lexer is inside a
string literal. It is separate so that encoders can be checked against it by
evaluation: `strRun` returns the decoded characters, or `none` as soon as the
input would leave the literal.

`run_strRun` connects the two: whatever `strRun` computes is what the full
lexer does.

`StringSafe d q enc` is the security property of an encoder for string literals
delimited by `q`: for every valid value `v`, the lexer stays inside the literal
while reading `enc v`, and the decoded content is exactly `v`.
-/

namespace LangSec.Sql

/-- The characters that start a string literal in each dialect. -/
def Dialect.stringQuotes : Dialect → List Char
  | .postgres => ['\'']
  | .mysql => ['\'', '"']

/-- Whether `c` can occur in a value at all. PostgreSQL text cannot contain NUL. -/
def Dialect.validChar (d : Dialect) (c : Char) : Bool :=
  !(d == .postgres && c == '\x00')

/-- Whether every character of `v` can occur in a value. -/
def Dialect.validValue (d : Dialect) (v : List Char) : Prop :=
  ∀ c ∈ v, d.validChar c = true

/-- Where the lexer is inside a string literal. -/
inductive SMode where
  /-- In the body. -/
  | body
  /-- Just read the quote character: the end, or the first half of a doubled quote. -/
  | quote
  /-- Just read a backslash (MySQL). -/
  | esc
  deriving Repr, DecidableEq

/-- The lexer mode corresponding to `m`, with accumulator `acc`. -/
def SMode.toMode (q : Char) (acc : List Char) : SMode → Mode
  | .body => .str q acc
  | .quote => .strQuote q acc
  | .esc => .strEsc q acc

/-- One lexer step inside a string literal delimited by `q`. Returns the next mode and
the characters to prepend to the (reversed) accumulator, or `none` if the step would
leave the literal or fail. -/
def strStep (d : Dialect) (q : Char) (m : SMode) (c : Char) : Option (SMode × List Char) :=
  if d == .postgres && c == '\x00' then none else
  match m with
  | .body =>
    if c == q then some (.quote, [])
    else if c == '\\' && d == .mysql then some (.esc, [])
    else some (.body, [c])
  | .quote => if c == q then some (.body, [q]) else none
  | .esc => some (.body, (mysqlUnescape c).reverse)

/-- Run `strStep` over a list of characters. On success, returns the final mode and the
decoded characters in reverse order. -/
def strRun (d : Dialect) (q : Char) : SMode → List Char → Option (SMode × List Char)
  | m, [] => some (m, [])
  | m, c :: cs =>
    match strStep d q m c with
    | none => none
    | some (m', δ) =>
      match strRun d q m' cs with
      | none => none
      | some (m'', out) => some (m'', out ++ δ)

theorem step_of_strStep {d : Dialect} {q : Char} {m m' : SMode} {c : Char} {δ : List Char}
    (h : strStep d q m c = some (m', δ)) (toks : List Token) (acc : List Char) :
    step d ⟨toks, m.toMode q acc⟩ c = .ok ⟨toks, m'.toMode q (δ ++ acc)⟩ := by
  unfold strStep at h
  unfold step
  by_cases hn : (d == .postgres && c == '\x00') = true
  · simp [hn] at h
  · simp only [hn, Bool.false_eq_true, ite_false] at h ⊢
    cases m with
    | body =>
      by_cases hq : (c == q) = true
      · simp only [hq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [SMode.toMode, hq]
      · by_cases he : (c == '\\' && d == .mysql) = true
        · simp only [hq, he, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [SMode.toMode, hq, he]
        · simp only [hq, he, Bool.false_eq_true, ite_false, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [SMode.toMode, hq, he, Bool.false_eq_true, ite_false]
          rfl
    | quote =>
      by_cases hq : (c == q) = true
      · simp only [hq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : c = q := by simpa using hq
        subst this
        simp [SMode.toMode]
      · simp [hq] at h
    | esc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- What `strRun` computes is what the lexer does, for any tokens and accumulator. -/
theorem run_of_strRun {d : Dialect} {q : Char} :
    ∀ {cs : List Char} {m m' : SMode} {out : List Char},
    strRun d q m cs = some (m', out) →
    ∀ (toks : List Token) (acc : List Char),
    run d ⟨toks, m.toMode q acc⟩ cs = .ok ⟨toks, m'.toMode q (out ++ acc)⟩ := by
  intro cs
  induction cs with
  | nil =>
    intro m m' out h toks acc
    simp only [strRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons c cs ih =>
    intro m m' out h toks acc
    simp only [strRun] at h
    split at h
    · contradiction
    · rename_i m₁ δ hs
      split at h
      · contradiction
      · rename_i m₂ out₂ hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [run, step_of_strStep hs toks acc]
        show run d ⟨toks, m₁.toMode q (δ ++ acc)⟩ cs = _
        rw [ih hr toks (δ ++ acc), List.append_assoc]

/-- The security property of an encoder for string literals delimited by `q`: for every
valid value `v`, lexing `enc v` from inside the literal stays inside it, and the decoded
content grows by exactly `v`. -/
def StringSafe (d : Dialect) (q : Char) (enc : List Char → List Char) : Prop :=
  ∀ v, d.validValue v → ∀ (toks : List Token) (acc : List Char),
    run d ⟨toks, .str q acc⟩ (enc v) = .ok ⟨toks, .str q (v.reverse ++ acc)⟩

/-- Round trip and confinement for the simplest query: a string-safe encoder, wrapped in
quotes, lexes to exactly one string token whose content is the value. -/
theorem lex_quoted_of_stringSafe {d : Dialect} {q : Char} {enc : List Char → List Char}
    (hq : q ∈ d.stringQuotes) (hs : StringSafe d q enc) (v : List Char)
    (hv : d.validValue v) :
    lexList d ([q] ++ enc v ++ [q]) = .ok [.str v] := by
  have hopen : run d State.init [q] = .ok ⟨[], .str q []⟩ := by
    cases d <;> simp [Dialect.stringQuotes] at hq <;> rcases hq with rfl | rfl <;> rfl
  have hclose : step d ⟨[], .str q v.reverse⟩ q = .ok ⟨[], .strQuote q v.reverse⟩ := by
    cases d <;> simp [Dialect.stringQuotes] at hq <;> rcases hq with rfl | rfl <;> rfl
  unfold lexList
  rw [List.append_assoc, run_append, hopen]
  show (run d ⟨[], .str q []⟩ (enc v ++ [q]) >>= finish d) = _
  rw [run_append, hs v hv [] [], List.append_nil]
  show (run d ⟨[], .str q v.reverse⟩ [q] >>= finish d) = _
  simp only [run, hclose]
  show finish d ⟨[], .strQuote q v.reverse⟩ = _
  simp [finish]

end LangSec.Sql
