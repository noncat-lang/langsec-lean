import Nonject.Core.Regex

/-!
# What the expressions match: concatenation, alternatives, repetition

Lemmas about `Regex.accepts` for building expressions that match given texts: a
sequence matches the concatenation of what its parts match, an alternative what either
matches, a repetition any concatenation of matches. For the expressions that describe
the texts of a template (`Tmpl.textRegex`).
-/

namespace Nonject.Core.Regex

theorem mkAlt_empty_right (a : Regex) : mkAlt a .empty = a := by
  cases a <;> rfl

theorem mkSeq_empty_right (a : Regex) : mkSeq a .empty = .empty := by
  cases a <;> rfl

theorem mkSeq_eps_right (a : Regex) : mkSeq a .eps = a := by
  cases a <;> rfl

theorem accepts_cons (r : Regex) (c : Char) (w : List Char) :
    r.accepts (c :: w) = (r.deriv c).accepts w := rfl

/-- `mkAlt` matches what `alt` matches, given `alt` at that text. -/
theorem accepts_mkAlt_of {w : List Char}
    (h : ∀ a b : Regex, (Regex.alt a b).accepts w = (a.accepts w || b.accepts w))
    (a b : Regex) : (mkAlt a b).accepts w = (a.accepts w || b.accepts w) := by
  unfold mkAlt
  split
  · simp [accepts_empty]
  · simp [accepts_empty]
  · split
    · subst_vars; simp
    · exact h _ _

theorem accepts_alt : ∀ (w : List Char) (a b : Regex),
    (Regex.alt a b).accepts w = (a.accepts w || b.accepts w)
  | [], _, _ => rfl
  | c :: w, a, b => by
    rw [accepts_cons, accepts_cons, accepts_cons]
    exact accepts_mkAlt_of (accepts_alt w) _ _

theorem accepts_mkAlt (a b : Regex) (w : List Char) :
    (mkAlt a b).accepts w = (a.accepts w || b.accepts w) :=
  accepts_mkAlt_of (accepts_alt w) a b

theorem accepts_seq_empty_left (b : Regex) : ∀ w, (Regex.seq .empty b).accepts w = false
  | [] => rfl
  | c :: w => by
    rw [accepts_cons]
    exact accepts_empty w

theorem accepts_seq_empty_right (a : Regex) : ∀ w, (Regex.seq a .empty).accepts w = false
  | [] => by simp [accepts, nullable]
  | c :: w => by
    rw [accepts_cons]
    simp only [deriv, mkSeq_empty_right, mkAlt_empty_right]
    split <;> exact accepts_empty w

theorem accepts_seq_eps_left (b : Regex) : ∀ w, (Regex.seq .eps b).accepts w = b.accepts w
  | [] => by simp [accepts, nullable]
  | c :: w => by
    rw [accepts_cons, accepts_cons]
    simp only [deriv, nullable, ite_true]
    rfl

theorem accepts_seq_eps_right (a : Regex) : ∀ w, (Regex.seq a .eps).accepts w = a.accepts w
  | [] => by simp [accepts, nullable]
  | c :: w => by
    rw [accepts_cons, accepts_cons]
    simp only [deriv, mkSeq_eps_right]
    split
    · rw [accepts_mkAlt, accepts_empty, Bool.or_false]
    · rfl

theorem accepts_mkSeq (a b : Regex) (w : List Char) :
    (mkSeq a b).accepts w = (Regex.seq a b).accepts w := by
  unfold mkSeq
  split
  · rw [accepts_empty, accepts_seq_empty_left]
  · rw [accepts_empty, accepts_seq_empty_right]
  · rw [accepts_seq_eps_left]
  · rw [accepts_seq_eps_right]
  · rfl

theorem accepts_seq_of_nullable {a : Regex} (ha : a.nullable = true) (b : Regex) :
    ∀ {w}, b.accepts w = true → (Regex.seq a b).accepts w = true
  | [], h => by simpa [accepts, nullable, ha] using h
  | c :: w, h => by
    rw [accepts_cons]
    simp only [deriv, ha, ite_true, accepts_mkAlt]
    rw [accepts_cons] at h
    simp [h]

/-- A sequence matches the concatenation of what its parts match. -/
theorem accepts_seq_of : ∀ {u : List Char} {a : Regex} (b : Regex) {w : List Char},
    a.accepts u = true → b.accepts w = true → (Regex.seq a b).accepts (u ++ w) = true
  | [], a, b, w, ha, hb => accepts_seq_of_nullable ha b hb
  | c :: u, a, b, w, ha, hb => by
    rw [List.cons_append, accepts_cons]
    rw [accepts_cons] at ha
    have ih := accepts_seq_of b ha hb
    simp only [deriv]
    split
    · rw [accepts_mkAlt, accepts_mkSeq, ih, Bool.true_or]
    · rw [accepts_mkSeq, ih]

theorem accepts_alt_left {a : Regex} (b : Regex) {w : List Char} (h : a.accepts w = true) :
    (Regex.alt a b).accepts w = true := by
  rw [accepts_alt, h, Bool.true_or]

theorem accepts_alt_right (a : Regex) {b : Regex} {w : List Char} (h : b.accepts w = true) :
    (Regex.alt a b).accepts w = true := by
  rw [accepts_alt, h, Bool.or_true]

theorem accepts_eps : (Regex.eps).accepts [] = true := rfl

theorem accepts_star_nil (a : Regex) : (Regex.star a).accepts [] = true := rfl

/-- A repetition matches a match followed by a repetition. -/
theorem accepts_star_append : ∀ {u : List Char} {a : Regex} {w : List Char},
    a.accepts u = true → (Regex.star a).accepts w = true → (Regex.star a).accepts (u ++ w) = true
  | [], _, _, _, hw => hw
  | c :: u, a, w, hu, hw => by
    rw [List.cons_append, accepts_cons]
    rw [accepts_cons] at hu
    simp only [deriv]
    rw [accepts_mkSeq]
    exact accepts_seq_of _ hu hw

theorem accepts_cls {k : CClass} {c : Char} (h : k.test c = true) : (Regex.cls k).accepts [c] = true := by
  simp [accepts, deriv, h, nullable]

/-- A repetition of a class matches the texts of its characters. -/
theorem accepts_star_cls {k : CClass} : ∀ {w : List Char}, (∀ c ∈ w, k.test c = true) →
    (Regex.star (.cls k)).accepts w = true
  | [], _ => rfl
  | c :: w, h => by
    have := accepts_star_append (u := [c]) (accepts_cls (h c (List.mem_cons_self ..)))
      (accepts_star_cls (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    simpa using this

theorem accepts_all (w : List Char) : Regex.all.accepts w = true :=
  accepts_star_cls (k := .noneOf []) (by simp [CClass.test])

theorem accepts_lit : ∀ cs : List Char, (lit cs).accepts cs = true
  | [] => rfl
  | [c] => accepts_cls (by simp [CClass.test])
  | c :: d :: cs => by
    have := accepts_seq_of (u := [c]) (lit (d :: cs)) (accepts_cls (k := .oneOf [c]) (by simp [CClass.test]))
      (accepts_lit (d :: cs))
    simpa [lit, chr] using this

end Nonject.Core.Regex
