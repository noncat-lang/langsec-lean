import Nonject.Core.Regex

/-!
# What the expressions match: concatenation, alternatives, repetition

Lemmas about `Regex.accepts` for building expressions that match given texts: a
sequence matches the concatenation of what its parts match, an alternative what either
matches, a repetition any concatenation of matches. For the expressions that describe
the texts of a template (`Tmpl.textRegex`). And the converse, for expressions built from
others (`Codec.image`): what a sequence or a repetition matches can be split.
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

/-- What a class matches is one character of it. -/
theorem accepts_cls_split {k : CClass} : ∀ {w : List Char}, (Regex.cls k).accepts w = true →
    ∃ c, w = [c] ∧ k.test c = true
  | [], h => by simp [accepts, nullable] at h
  | [c], h => by
    refine ⟨c, rfl, ?_⟩
    simp only [accepts, deriv] at h
    split at h
    · assumption
    · simp [nullable] at h
  | c :: d :: w, h => by
    simp only [accepts_cons, deriv] at h
    split at h <;> simp [deriv, accepts_empty] at h

/-- What a sequence matches is a match of each part, one after the other. -/
theorem accepts_seq_split : ∀ {w : List Char} {a b : Regex}, (Regex.seq a b).accepts w = true →
    ∃ u v, w = u ++ v ∧ a.accepts u = true ∧ b.accepts v = true
  | [], a, b, h => by
    simp only [accepts, nullable, Bool.and_eq_true] at h
    exact ⟨[], [], rfl, h.1, h.2⟩
  | c :: w, a, b, h => by
    have left : (Regex.seq (a.deriv c) b).accepts w = true →
        ∃ u v, c :: w = u ++ v ∧ a.accepts u = true ∧ b.accepts v = true := fun h => by
      obtain ⟨u, v, rfl, hu, hv⟩ := accepts_seq_split h
      exact ⟨c :: u, v, rfl, hu, hv⟩
    rw [accepts_cons] at h
    simp only [deriv] at h
    split at h
    · rename_i ha
      rw [accepts_mkAlt, accepts_mkSeq, Bool.or_eq_true] at h
      rcases h with h | h
      · exact left h
      · exact ⟨[], c :: w, rfl, ha, h⟩
    · rw [accepts_mkSeq] at h
      exact left h

/-- To show something about what a repetition matches: show it for the empty text, and
for a match followed by a text it holds for. -/
theorem accepts_star_induction {a : Regex} {p : List Char → Prop} (nil : p [])
    (step : ∀ u v, a.accepts u = true → p v → p (u ++ v)) :
    ∀ {w : List Char}, (Regex.star a).accepts w = true → p w
  | [], _ => nil
  | c :: w, h => by
    rw [accepts_cons] at h
    simp only [deriv] at h
    rw [accepts_mkSeq] at h
    obtain ⟨u, v, hw, hu, hv⟩ := accepts_seq_split h
    have : v.length < (c :: w).length := by simp [hw]; omega
    have := step (c :: u) v hu (accepts_star_induction nil step hv)
    rwa [List.cons_append, ← hw] at this
termination_by w => w.length

/-- A repetition matches what two repetitions match one after the other. -/
theorem accepts_star_star {a : Regex} {u w : List Char} (hu : (Regex.star a).accepts u = true)
    (hw : (Regex.star a).accepts w = true) : (Regex.star a).accepts (u ++ w) = true :=
  accepts_star_induction (p := fun u => (Regex.star a).accepts (u ++ w) = true) hw
    (fun x y hx hy => by rw [List.append_assoc]; exact accepts_star_append hx hy) hu

/-- One match is a repetition. -/
theorem accepts_star_one {a : Regex} {u : List Char} (hu : a.accepts u = true) :
    (Regex.star a).accepts u = true := by
  simpa using accepts_star_append hu (accepts_star_nil a)

/-- If repetitions of `b` match all that `a` matches, they match its repetitions. -/
theorem accepts_star_of {a b : Regex}
    (h : ∀ u, a.accepts u = true → (Regex.star b).accepts u = true) {w : List Char}
    (hw : (Regex.star a).accepts w = true) : (Regex.star b).accepts w = true :=
  accepts_star_induction (p := fun w => (Regex.star b).accepts w = true) rfl
    (fun u _ hu hv => accepts_star_star (h u hu) hv) hw

end Nonject.Core.Regex
