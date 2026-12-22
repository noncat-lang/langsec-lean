import Nonject.Fmt.Template
import Nonject.Core.GuardText

/-!
# The texts a template writes

`Tmpl.textRegex out t` matches every text `render enc t v` for values the guards let
through, if `out h` matches every text `enc h` writes for the hole `h`
(`Tmpl.textRegex_accepts`).
-/

namespace Nonject.Fmt

open Nonject.Core

variable {H : Type}

/-- The items of a repetition: none, or `body` followed by `sep body` for each further
item, and `sep` at the end unless `join`. -/
def listRegex (join : Bool) (sep body : Regex) : Regex :=
  .alt .eps (.seq body (.seq (.star (.seq sep body)) (if join then .eps else sep)))

/-- An expression for the texts the template writes, given one for each hole. -/
def Tmpl.textRegex (out : H → Regex) : Tmpl H → Regex
  | .nil => .eps
  | .lit cs k => .seq (Regex.lit cs) (k.textRegex out)
  | .hole h k => .seq (out h) (k.textRegex out)
  | .rep j _ sep body k => .seq (listRegex j (Regex.lit sep) (body.textRegex out)) (k.textRegex out)

theorem renderRest_accepts {f : Val → List Char} {sep : List Char} {B : Regex} {p : Val → Prop}
    (hf : ∀ x, p x → B.accepts (f x) = true) :
    ∀ rest, AccList p false rest →
      (Regex.star (.seq (Regex.lit sep) B)).accepts (renderRest f sep rest) = true
  | .icons x rest, ⟨hx, hr⟩ => by
    simp only [renderRest]
    rw [← List.append_assoc]
    exact Regex.accepts_star_append (Regex.accepts_seq_of _ (Regex.accepts_lit sep) (hf x hx))
      (renderRest_accepts hf rest hr)
  | .inil, _ => rfl
  | .nil, h | .str .., h | .rep .., h => by simp [AccList] at h

theorem renderList_accepts {f : Val → List Char} {j : Bool} {ne : Bool} {sep : List Char}
    {B : Regex} {p : Val → Prop} (hf : ∀ x, p x → B.accepts (f x) = true) :
    ∀ items, AccList p ne items →
      (listRegex j (Regex.lit sep) B).accepts (renderList f j sep items) = true
  | .icons x rest, ⟨hx, hr⟩ => by
    simp only [renderList, listRegex]
    apply Regex.accepts_alt_right
    apply Regex.accepts_seq_of _ (hf x hx)
    apply Regex.accepts_seq_of _ (renderRest_accepts hf rest hr)
    cases j
    · exact Regex.accepts_lit sep
    · rfl
  | .inil, _ => Regex.accepts_alt_left _ rfl
  | .nil, h | .str .., h | .rep .., h => by simp [AccList] at h

/-- **The template writes what `textRegex` matches**, for the values the guards let
through. -/
theorem Tmpl.textRegex_accepts {enc : H → List Char → List Char} {acc : H → List Char → Prop}
    {out : H → Regex} (hout : ∀ h x, acc h x → (out h).accepts (enc h x) = true) :
    ∀ (t : Tmpl H) (v : Val), AccV acc t v → (t.textRegex out).accepts (render enc t v) = true
  | .nil, .nil, _ => rfl
  | .lit cs k, v, hv => by
    simp only [textRegex, render]
    exact Regex.accepts_seq_of _ (Regex.accepts_lit cs) (textRegex_accepts hout k v hv)
  | .hole h k, .str x v, ⟨hx, hv⟩ => by
    simp only [textRegex, render]
    exact Regex.accepts_seq_of _ (hout h x hx) (textRegex_accepts hout k v hv)
  | .rep j ne sep body k, .rep items v, ⟨hi, hv⟩ => by
    simp only [textRegex, render]
    exact Regex.accepts_seq_of _
      (renderList_accepts (fun x hx => textRegex_accepts hout body x hx) items hi)
      (textRegex_accepts hout k v hv)
  | .nil, .str .., h | .nil, .rep .., h | .nil, .inil, h | .nil, .icons .., h => by
    simp [AccV] at h
  | .hole .., .nil, h | .hole .., .rep .., h | .hole .., .inil, h | .hole .., .icons .., h => by
    simp [AccV] at h
  | .rep .., .nil, h | .rep .., .str .., h | .rep .., .inil, h | .rep .., .icons .., h => by
    simp [AccV] at h

end Nonject.Fmt
