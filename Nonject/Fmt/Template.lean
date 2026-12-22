import Nonject.Core.Branch

/-!
# Templates with repetition, and the main statement (R)

A `Format` is a consumer's lexer with its contexts (`Core.Lexer`, `Core.Context`),
plus what the analysis of templates needs: equality of modes and frames, and token
*kinds* (`key`): different sub-modes may end in the same kind of token, as a CSV
field with and without quotes.

A `Tmpl` is a template: constant text, holes, and repetitions of a sub-template
(`join`: separator between the items, `terminated`: separator after each item).
`Val` is the matching tree of values.

`analyze` runs the lexer over the constant text and computes, for every hole, its
place; the guard is checked there (`HoleSem.ends`), and the text after the hole
must continue the token in the same way from every sub-mode the guard may end in.
A repetition must come back to the state it started in (a fixpoint), so the result
holds for every number of items. The result is a *skeleton*: constant tokens, and
for each hole the token that holds its value.

`analyze_sound` is the main statement (R): if the analysis succeeds, then for all
values the guards let through, the text lexes to the skeleton filled with the
values (as read back). The token sequence, and so the parse tree of any
deterministic parser on top of it, does not depend on the values except through the
content of the hole tokens.
-/

namespace Nonject.Fmt

open Nonject.Core Lexer

/-- A consumer's lexer and contexts, with what the analysis of templates needs. -/
structure Format where
  L : Lexer
  C : Context L
  modeEq : DecidableEq L.Mode
  fEq : DecidableEq C.F
  /-- Token kinds: sub-modes with the same key end in the same token. -/
  K : Type
  kEq : DecidableEq K
  key : C.S → K
  tok_key : ∀ {s s' : C.S}, key s = key s' → ∀ f c, C.tok s f c = C.tok s' f c
  /-- Whether the input may end in sub-mode `s` with frame `f`: the token is complete. -/
  finalF : C.S → C.F → Bool
  finalF_ok : ∀ {s f}, finalF s f = true → ∀ acc,
    L.finish (C.toMode s f acc) = .ok [C.tok s f acc.reverse]
  name : String
  tokText : L.Tok → String
  errText : L.Err → String
  /-- A harmless value, for the other holes of a counterexample. -/
  sample : String := "a"
  /-- Tokens that show an injection; counterexamples with one are preferred. -/
  marker : L.Tok → Bool := fun _ => false
  /-- Characters to try in counterexample search (the specials of the format). -/
  attackChars : List Char := []
  /-- Whole values to try in counterexample search. -/
  attacks : List String := []
  /-- What the consumer's parser makes of the tokens, as tokens: for example, dropping
  trailing empty fields. Used only to find and confirm counterexamples: a proof is about
  the tokens before it. So if it drops or merges tokens depending on their content, give
  those tokens a kind of their own (as `Java.split` does for empty fields), or a site can
  be proved although the consumer's result varies (`SiteSpec.SoundNorm`). -/
  normalize : List L.Tok → List L.Tok := id
  /-- The kind of a token, for comparing tokens whose content may differ. -/
  shape : L.Tok → String := fun _ => ""
  /-- The kind of a token does not depend on its content (the token's sub-mode and frame
  fix it). Counterexamples rely on it: tokens of other kinds cannot come from the same
  skeleton (`fill_shapes`). -/
  shape_tok : ∀ s f c c', shape (C.tok s f c) = shape (C.tok s f c') := by intros; rfl
  /-- Token kinds whose content is read as another language: its name, and whether it
  is code (then the content may not stay opaque). -/
  nested : K → Option (String × Bool) := fun _ => none
  /-- Token kinds that are code of the language itself (identifiers and keywords of SQL):
  a value may not be part of one, whatever its guard lets through. -/
  code : K → Bool := fun _ => false
  /-- Sub-modes where a value must be the text of a nested site (`Part.nest`), and why. -/
  nestOnly : C.S → Option String := fun _ => none
  /-- Token kinds whose content ends with a constant text that belongs to the delimiter
  (`</script` of a script): the text. It is not part of a nested site's text. -/
  closing : K → List Char := fun _ => []

/-- A format from a context whose token depends on the sub-mode only through its
identity: the sub-modes are the token kinds, and the input may end where the context
says. -/
def Format.ofContext (L : Lexer) (C : Context L) [DecidableEq L.Mode] [DecidableEq C.F]
    (name : String) (tokText : L.Tok → String) (errText : L.Err → String) : Format where
  L := L
  C := C
  modeEq := inferInstance
  fEq := inferInstance
  K := C.S
  kEq := C.sEq
  key := id
  tok_key h _ _ := by simp only [id] at h; rw [h]
  finalF s _ := C.final s
  finalF_ok h acc := C.final_ok h _ acc
  name := name
  tokText := tokText
  errText := errText

instance (F : Format) : DecidableEq F.L.Mode := F.modeEq
instance (F : Format) : DecidableEq F.C.F := F.fEq
instance (F : Format) : DecidableEq F.K := F.kEq
instance (F : Format) : DecidableEq F.C.S := F.C.sEq
instance (F : Format) : DecidableEq F.L.Tok := F.L.tokEq

/-- A template. -/
inductive Tmpl (H : Type) where
  | nil
  | lit (cs : List Char) (k : Tmpl H)
  | hole (h : H) (k : Tmpl H)
  /-- `join`: `sep` between the items; else `sep` after each item. `nonEmpty`: the
  program never writes an empty list. -/
  | rep (join : Bool) (nonEmpty : Bool) (sep : List Char) (body : Tmpl H) (k : Tmpl H)
  deriving Repr

/-- The values for a template: a string per hole, a list of item values per repetition. -/
inductive Val where
  | nil
  | str (v : List Char) (k : Val)
  | rep (items : Val) (k : Val)
  | inil
  | icons (x rest : Val)
  deriving Repr, DecidableEq, Inhabited

variable {H : Type}

/-- The items after the first, each preceded by `sep`. -/
def renderRest (f : Val → List Char) (sep : List Char) : Val → List Char
  | .icons x rest => sep ++ (f x ++ renderRest f sep rest)
  | _ => []

/-- The items of a repetition, each written by `f`, with `sep` between them (`join`) or
after each of them. -/
def renderList (f : Val → List Char) (join : Bool) (sep : List Char) : Val → List Char
  | .icons x rest => f x ++ (renderRest f sep rest ++ (if join then [] else sep))
  | _ => []

/-- The text the program writes. -/
def render (enc : H → List Char → List Char) : Tmpl H → Val → List Char
  | .nil, _ => []
  | .lit cs k, v => cs ++ render enc k v
  | .hole h k, .str x v => enc h x ++ render enc k v
  | .rep j _ sep body k, .rep items v => renderList (render enc body) j sep items ++ render enc k v
  | _, _ => []

/-- The values of a list, with `ne`: the list must not be empty. -/
def AccList (p : Val → Prop) (ne : Bool) : Val → Prop
  | .inil => ne = false
  | .icons x rest => p x ∧ AccList p false rest
  | _ => False

/-- The values the guards let through, in the shape of the template. -/
def AccV (acc : H → List Char → Prop) : Tmpl H → Val → Prop
  | .nil, .nil => True
  | .lit _ k, v => AccV acc k v
  | .hole h k, .str x v => acc h x ∧ AccV acc k v
  | .rep _ ne _ body k, .rep items v => AccList (AccV acc body) ne items ∧ AccV acc k v
  | _, _ => False

/-- What the analysis needs to know about the holes' guards. -/
structure HoleSem (F : Format) (H : Type) where
  enc : H → List Char → List Char
  read : H → List Char → List Char
  acc : H → List Char → Prop
  /-- The sub-modes where the written value may end, if the guard is safe in `s0`. -/
  ends : H → F.C.S → Option (List F.C.S)
  ok : ∀ {h s0 E}, ends h s0 = some E → ∀ v, acc h v → ∀ (T : List F.L.Tok) (f : F.C.F) a,
    ∃ e ∈ E, run F.L ⟨T, F.C.toMode s0 f a⟩ (enc h v) =
      .ok ⟨T, F.C.toMode e f ((read h v).reverse ++ a)⟩

variable {F : Format}

/-- Where the analysis is: in a known mode, or inside the token of a hole whose value
is not known (`E`: the possible sub-modes; the content is `pr.reverse ++ value ++
po.reverse`), or past the end of the text. -/
inductive AState (F : Format) where
  | conc (m : F.L.Mode)
  | pend (E : List F.C.S) (f : F.C.F) (pr po : List Char)
  | done
  deriving DecidableEq

/-- The end of the input. -/
inductive Fin (F : Format) where
  | toks (ts : List F.L.Tok)
  | close (s : F.C.S) (f : F.C.F) (pr po : List Char)

def finToks : Fin F → List Char → List F.L.Tok
  | .toks ts, _ => ts
  | .close s f pr po, w => [F.C.tok s f (pr.reverse ++ w ++ po.reverse)]

/-- The skeleton, in the order of the template. -/
inductive Skel (F : Format) (H : Type) where
  | ret
  | toks (ts : List F.L.Tok) (k : Skel F H)
  /-- The token of the last hole, with sub-mode `s`, frame `f` and constant content. -/
  | close (s : F.C.S) (f : F.C.F) (pr po : List Char) (k : Skel F H)
  /-- The next value. -/
  | take (h : H) (k : Skel F H)
  /-- A list: the first item, the separator and an item after the first, and the rest
  of the template after an empty and after a non-empty list. -/
  | rep (join : Bool) (first sep next kEmpty kNonEmpty : Skel F H)
  /-- The end of the text. -/
  | fin (z : Fin F)

/-- Fill the skeleton of the items after the first. -/
def fillRest (fs fb : List Char → Val → List F.L.Tok × List Char) :
    List Char → Val → List F.L.Tok × List Char
  | w, .icons x rest =>
    let r1 := fs w .nil
    let r2 := fb r1.2 x
    let r3 := fillRest fs fb r2.2 rest
    (r1.1 ++ (r2.1 ++ r3.1), r3.2)
  | w, _ => ([], w)

/-- Fill the skeleton with values: the tokens, and the value whose token is still open. -/
def fill (read : H → List Char → List Char) : Skel F H → List Char → Val → List F.L.Tok × List Char
  | .ret, w, _ => ([], w)
  | .toks ts k, w, v => let r := fill read k w v; (ts ++ r.1, r.2)
  | .close s f pr po k, w, v =>
    let r := fill read k w v
    (F.C.tok s f (pr.reverse ++ w ++ po.reverse) :: r.1, r.2)
  | .take h k, _, .str x v => fill read k (read h x) v
  | .rep j b0 sL bL _ kN, w, .rep (.icons x rest) v =>
    let r0 := fill read b0 w x
    let r1 := fillRest (fill read sL) (fill read bL) r0.2 rest
    let r2 := if j then ([], r1.2) else fill read sL r1.2 .nil
    let r3 := fill read kN r2.2 v
    (r0.1 ++ (r1.1 ++ (r2.1 ++ r3.1)), r3.2)
  | .rep _ _ _ _ kE _, w, .rep _ v => fill read kE w v
  | .fin z, w, _ => (finToks z w, w)
  | _, w, _ => ([], w)

/-! ## Values of the same form -/

/-- Two values of the same form: the same number of items in every repetition; the
strings may differ. -/
def Val.like : Val → Val → Bool
  | .nil, .nil => true
  | .str _ k, .str _ k' => Val.like k k'
  | .rep i k, .rep i' k' => Val.like i i' && Val.like k k'
  | .inil, .inil => true
  | .icons x r, .icons x' r' => Val.like x x' && Val.like r r'
  | _, _ => false

/-- The value as a Lean term (for a theorem a user can keep). -/
def Val.toLean : Val → String
  | .nil => ".nil"
  | .str x k => s!"(.str {repr (String.ofList x)}.toList {Val.toLean k})"
  | .rep i k => s!"(.rep {Val.toLean i} {Val.toLean k})"
  | .inil => ".inil"
  | .icons x r => s!"(.icons {Val.toLean x} {Val.toLean r})"

theorem fillRest_shapes {fs fb : List Char → Val → List F.L.Tok × List Char}
    (hs : ∀ w w', (fs w .nil).1.map F.shape = (fs w' .nil).1.map F.shape)
    (hb : ∀ w w' x x', x.like x' = true → (fb w x).1.map F.shape = (fb w' x').1.map F.shape) :
    ∀ (v v' : Val) (w w' : List Char), v.like v' = true →
      (fillRest fs fb w v).1.map F.shape = (fillRest fs fb w' v').1.map F.shape := by
  intro v
  induction v with
  | icons x r _ ihr =>
    intro v' w w' h
    cases v' with
    | icons x' r' =>
      simp only [Val.like, Bool.and_eq_true] at h
      simp only [fillRest, List.map_append]
      rw [hs w w', hb _ _ x x' h.1, ihr r' _ _ h.2]
    | _ => simp [Val.like] at h
  | _ =>
    intro v' w w' h
    cases v' <;> simp_all [Val.like, fillRest]

/-- **The kinds of the tokens do not depend on the values' strings**: values of the same
form fill a skeleton with tokens of the same kinds. -/
theorem fill_shapes (read : H → List Char → List Char) :
    ∀ (sk : Skel F H) (w w' : List Char) (v v' : Val), v.like v' = true →
      (fill read sk w v).1.map F.shape = (fill read sk w' v').1.map F.shape := by
  intro sk
  induction sk with
  | ret => intros; simp [fill]
  | toks ts k ih =>
    intro w w' v v' h
    simp only [fill, List.map_append]
    rw [ih w w' v v' h]
  | close s f pr po k ih =>
    intro w w' v v' h
    simp only [fill, List.map_cons]
    rw [F.shape_tok s f _ (pr.reverse ++ w' ++ po.reverse), ih w w' v v' h]
  | take h k ih =>
    intro w w' v v' hl
    cases v <;> cases v' <;> simp only [Val.like, Bool.false_eq_true] at hl <;> simp only [fill]
    exact ih _ _ _ _ hl
  | rep j b0 sL bL kE kN ih0 ihS ihB ihE ihN =>
    intro w w' v v' hl
    cases v with
    | rep items k =>
      cases v' with
      | rep items' k' =>
        simp only [Val.like, Bool.and_eq_true] at hl
        obtain ⟨hi, hk⟩ := hl
        cases items with
        | icons x r =>
          cases items' with
          | icons x' r' =>
            simp only [Val.like, Bool.and_eq_true] at hi
            simp only [fill, List.map_append]
            have hR := fillRest_shapes (fs := fill read sL) (fb := fill read bL)
              (fun w w' => ihS w w' .nil .nil rfl) (fun w w' x x' h => ihB w w' x x' h)
              r r' (fill read b0 w x).2 (fill read b0 w' x').2 hi.2
            have e2 : ∀ a a', ((if j then ([], a) else fill read sL a .nil).1).map F.shape =
                ((if j then ([], a') else fill read sL a' .nil).1).map F.shape := by
              intro a a'; cases j
              · exact ihS a a' .nil .nil rfl
              · rfl
            rw [ih0 w w' x x' hi.1, hR, List.append_cancel_left_eq, List.append_cancel_left_eq]
            rw [ihN _ _ k k' hk]
            exact congrArg (· ++ _) (e2 _ _)
          | _ => simp [Val.like] at hi
        | _ =>
          cases items' <;> simp only [Val.like, Bool.false_eq_true] at hi <;> simp only [fill] <;>
            exact ihE _ _ _ _ hk
      | _ => simp [Val.like] at hl
    | _ => cases v' <;> simp_all [Val.like, fill]
  | fin z =>
    intro w w' v v' _
    cases z <;> simp only [fill, finToks, List.map_cons, List.map_nil]
    rw [F.shape_tok]

/-- Why the analysis rejects a template. -/
inductive AErr (F : Format) (H : Type) where
  | lex (e : F.L.Err)
  | holeContext (h : H) (msg : String)
  /-- The guard of `h` is not proved safe in sub-mode `s0`. -/
  | notSafe (h : H) (s0 : F.C.S)
  | afterHole (msg : String)
  | rep (msg : String)
  | finish (msg : String)

/-! ## Following constant text -/

/-- How constant text continues a token from one sub-mode. -/
inductive WRes (F : Format) where
  | within (s : F.C.S) (out : List Char)
  /-- The token ended in sub-mode `s`; `rest` is lexed from `m`. -/
  | left (s : F.C.S) (out : List Char) (m : F.L.Mode) (rest : List Char)
  | fail

def walk1 (f : F.C.F) : F.C.S → List Char → List Char → WRes F
  | s, [], out => .within s out
  | s, c :: cs, out =>
    match F.C.leave s c with
    | some (.consume k) => .left s out (k f) cs
    | some (.reprocess k) => .left s out (k f) (c :: cs)
    | none =>
      match F.C.sub s c with
      | none => .fail
      | some (s', δ) => walk1 f s' cs (δ ++ out)

theorem walk1_within {f : F.C.F} : ∀ {cs : List Char} {s s' : F.C.S} {out out' : List Char},
    walk1 f s cs out = .within s' out' → ∀ (T : List F.L.Tok) (A : List Char),
    run F.L ⟨T, F.C.toMode s f (out ++ A)⟩ cs = .ok ⟨T, F.C.toMode s' f (out' ++ A)⟩ := by
  intro cs
  induction cs with
  | nil =>
    intro s s' out out' h T A
    simp only [walk1, WRes.within.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons c cs ih =>
    intro s s' out out' h T A
    simp only [walk1] at h
    split at h
    · contradiction
    · contradiction
    · split at h
      · contradiction
      · rename_i s₁ δ hs
        simp only [run, F.C.sub_ok hs f (out ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact ih h T A

theorem walk1_left {f : F.C.F} : ∀ {cs : List Char} {s s' : F.C.S} {out out' rest : List Char}
    {m : F.L.Mode}, walk1 f s cs out = .left s' out' m rest → ∀ (T : List F.L.Tok) (A : List Char),
    run F.L ⟨T, F.C.toMode s f (out ++ A)⟩ cs =
      run F.L ⟨F.C.tok s' f (out' ++ A).reverse :: T, m⟩ rest := by
  intro cs
  induction cs with
  | nil => intro s s' out out' rest m h; simp [walk1] at h
  | cons c cs ih =>
    intro s s' out out' rest m h T A
    simp only [walk1] at h
    split at h
    · rename_i k hl
      simp only [WRes.left.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [run, F.C.leave_consume hl f (out ++ A)]
      rfl
    · rename_i k hl
      simp only [WRes.left.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact run_emitThen (F.C.leave_reprocess hl f (out ++ A)) T cs
    · split at h
      · contradiction
      · rename_i s₁ δ hs
        simp only [run, F.C.sub_ok hs f (out ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact ih h T A

/-- How constant text continues the token from every possible sub-mode. -/
inductive WAll (F : Format) where
  | within (E : List F.C.S) (out : List Char)
  | left (s : F.C.S) (out : List Char) (m : F.L.Mode) (rest : List Char)

def withinOut (out : List Char) : WRes F → Bool
  | .within _ o => decide (o = out)
  | _ => false

def withinState : WRes F → Option F.C.S
  | .within s _ => some s
  | _ => none

def leftSame (s : F.C.S) (out : List Char) (m : F.L.Mode) (rest : List Char) : WRes F → Bool
  | .left s' o m' r => decide (F.key s' = F.key s) && decide (o = out) && decide (m' = m) &&
      decide (r = rest)
  | _ => false

/-- The constant text `cs` continues the token in the same way from every sub-mode of `E`. -/
def walkAll (f : F.C.F) (cs po : List Char) (E : List F.C.S) : Option (WAll F) :=
  match E with
  | [] => none
  | e0 :: _ =>
    match walk1 f e0 cs po with
    | .within _ out =>
      if E.all (fun e => withinOut out (walk1 f e cs po)) then
        some (.within (E.filterMap fun e => withinState (walk1 f e cs po)) out)
      else none
    | .left s out m rest =>
      if E.all (fun e => leftSame s out m rest (walk1 f e cs po)) then some (.left s out m rest)
      else none
    | .fail => none

/-! ## The analysis -/

def wrapClose : Option (F.C.S × F.C.F × List Char × List Char) → Skel F H → Skel F H
  | none, k => k
  | some (s, f, pr, po), k => .close s f pr po k

/-- Constant text from a state: the token it closes (if any), the constant tokens, and the
state after it. -/
def anLit (cs : List Char) : AState F →
    Except (AErr F H) (Option (F.C.S × F.C.F × List Char × List Char) × List F.L.Tok × AState F)
  | .conc m =>
    match run F.L ⟨[], m⟩ cs with
    | .ok st => .ok (none, st.toks.reverse, .conc st.mode)
    | .error e => .error (.lex e)
  | .pend E f pr po =>
    match walkAll f cs po E with
    | some (.within E' out) => .ok (none, [], .pend E' f pr out)
    | some (.left s out m rest) =>
      match run F.L ⟨[], m⟩ rest with
      | .ok st => .ok (some (s, f, pr, out), st.toks.reverse, .conc st.mode)
      | .error e => .error (.lex e)
    | none => .error (.afterHole
        "the text after the hole cannot be lexed inside its token, or does not continue it in the same way for every spelling of the value")
  | .done => .error (.finish "text after the end")

def finishAbs : AState F → Except (AErr F H) (Fin F)
  | .conc m =>
    match F.L.finish m with
    | .ok e => .ok (.toks e.reverse)
    | .error x => .error (.lex x)
  | .pend [] .. => .error (.finish "no sub-mode")
  | .pend (e0 :: es) f pr po =>
    if (e0 :: es).all (fun e => F.finalF e f && decide (F.key e = F.key e0)) then
      .ok (.close e0 f pr po)
    else .error (.finish "the token of the last hole is not complete at the end of the text")
  | .done => .error (.finish "text after the end")

/-- Analyse a template from a state. With `top`, the template runs to the end of the
text; else it is the body of a repetition. -/
def an (sem : HoleSem F H) (top : Bool) : Tmpl H → AState F →
    Except (AErr F H) (Skel F H × AState F)
  | .nil, a =>
    if top then
      match finishAbs a with
      | .ok z => .ok (.fin z, .done)
      | .error e => .error e
    else .ok (.ret, a)
  | .lit cs k, a =>
    match anLit cs a with
    | .error e => .error e
    | .ok (ci, ts, a1) =>
      match an sem top k a1 with
      | .error e => .error e
      | .ok (sk, a2) => .ok (wrapClose ci (.toks ts sk), a2)
  | .hole h k, .conc m =>
    match F.C.recognize m with
    | .error msg => .error (.holeContext h msg)
    | .ok (s0, f, A) =>
      match sem.ends h s0 with
      | none => .error (.notSafe h s0)
      | some E =>
        match an sem top k (.pend E f A []) with
        | .error e => .error e
        | .ok (sk, a') => .ok (.take h sk, a')
  | .hole _ _, _ => .error (.afterHole "two holes in one token (one hole per token)")
  | .rep j ne sep body k, a0 =>
    -- The first item, then the separator and an item until the state repeats.
    match an sem false body a0 with
    | .error e => .error e
    | .ok (b0, a1) =>
      match anLit sep a1 with
      | .error e => .error e
      | .ok (ci, ts, b) =>
        match an sem false body b with
        | .error e => .error e
        | .ok (bL, a1') =>
          if a1' = a1 then
            match an sem top k (if j then a1 else b) with
            | .error e => .error e
            | .ok (kN, rN) =>
              if ne then .ok (.rep j b0 (wrapClose ci (.toks ts .ret)) bL kN kN, rN)
              else
                match an sem top k a0 with
                | .error e => .error e
                | .ok (kE, rE) =>
                  if rE = rN then .ok (.rep j b0 (wrapClose ci (.toks ts .ret)) bL kE kN, rN)
                  else .error (.rep
                    "an empty list leads to a different state after the list than a non-empty one; if the program never writes an empty list, declare it non-empty")
          else .error (.rep
            "the items do not lead back to the same state: the second item is lexed differently from the third")

/-- The result of the analysis. -/
structure Analysis (F : Format) (H : Type) where
  skel : Skel F H

/-- Analyse a template. -/
def analyze (sem : HoleSem F H) (t : Tmpl H) : Except (AErr F H) (Analysis F H) :=
  match an sem true t (.conc F.L.init) with
  | .error e => .error e
  | .ok (sk, a) => if a = .done then .ok ⟨sk⟩ else .error (.finish "the text does not end")

/-- The tokens the analysis predicts for the values. -/
def Analysis.expected (A : Analysis F H) (read : H → List Char → List Char) (v : Val) :
    List F.L.Tok :=
  (fill read A.skel [] v).1

/-! ## Soundness -/

/-- The analysis state describes the lexer's mode, with `w` the value of the open token. -/
def Inv : AState F → List Char → F.L.Mode → Prop
  | .conc m', _, m => m = m'
  | .pend E f pr po, w, m => ∃ e ∈ E, m = F.C.toMode e f (po ++ w.reverse ++ pr)
  | .done, _, _ => False

/-- The lexer's state after the text: the tokens `r.1` were added to `T`, and the mode is
described by the analysis state; past the end, finishing gives the tokens. -/
def Out : AState F → List F.L.Tok × List Char → List F.L.Tok → F.L.State → Prop
  | .done, r, T, st => finishState F.L st = .ok (T.reverse ++ r.1)
  | .conc m, r, T, st => st.toks = r.1.reverse ++ T ∧ Inv (.conc m) r.2 st.mode
  | .pend E f pr po, r, T, st => st.toks = r.1.reverse ++ T ∧ Inv (.pend E f pr po) r.2 st.mode

theorem out_live {a : AState F} (h : a ≠ .done) {r T st} :
    Out a r T st ↔ st.toks = r.1.reverse ++ T ∧ Inv a r.2 st.mode := by
  cases a <;> simp_all [Out]

theorem out_prepend (a : AState F) (ts t1 : List F.L.Tok) (w : List Char) (T st) :
    Out a (ts ++ t1, w) T st ↔ Out a (t1, w) (ts.reverse ++ T) st := by
  cases a <;> simp [Out, List.reverse_append, List.append_assoc]

theorem finish_sound {a : AState F} {z : Fin F} (h : finishAbs (H := H) a = .ok z)
    {w : List Char} {m : F.L.Mode} (hi : Inv a w m) (T : List F.L.Tok) :
    finishState F.L ⟨T, m⟩ = .ok (T.reverse ++ finToks z w) := by
  cases a with
  | conc m0 =>
    simp only [Inv] at hi
    subst hi
    simp only [finishAbs] at h
    split at h
    · rename_i e he
      simp only [Except.ok.injEq] at h
      subst h
      simp [finishState, he, finToks]
    · contradiction
  | pend E f pr po =>
    obtain ⟨e, he, rfl⟩ := hi
    cases E with
    | nil => simp at he
    | cons e0 es =>
      simp only [finishAbs] at h
      split at h
      · rename_i hall
        simp only [Except.ok.injEq] at h
        subst h
        have hw := List.all_eq_true.mp hall e he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        simp only [finishState, F.finalF_ok hw.1, finToks, F.tok_key hw.2]
        simp
      · contradiction
  | done => exact hi.elim

def closeToks : Option (F.C.S × F.C.F × List Char × List Char) → List Char → List F.L.Tok
  | none, _ => []
  | some (s, f, pr, po), w => [F.C.tok s f (pr.reverse ++ w ++ po.reverse)]

theorem fill_wrapClose (read : H → List Char → List Char) (ci) (k : Skel F H) (w : List Char)
    (v : Val) : fill read (wrapClose ci k) w v =
      (closeToks ci w ++ (fill read k w v).1, (fill read k w v).2) := by
  cases ci with
  | none => rfl
  | some x => obtain ⟨s, f, pr, po⟩ := x; rfl

theorem walkAll_within {f : F.C.F} {cs po : List Char} {E E' : List F.C.S} {out : List Char}
    (h : walkAll f cs po E = some (.within E' out)) :
    ∀ e ∈ E, ∃ e' ∈ E', walk1 f e cs po = .within e' out := by
  unfold walkAll at h
  split at h
  · contradiction
  · rename_i e0 es
    split at h
    · rename_i s0 out0 h0
      split at h
      · rename_i hall
        simp only [Option.some.injEq, WAll.within.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro e he
        have hw := List.all_eq_true.mp hall e he
        cases hr : walk1 f e cs po with
        | within s' o =>
          rw [hr] at hw
          simp only [withinOut, decide_eq_true_eq] at hw
          subst hw
          exact ⟨s', List.mem_filterMap.mpr ⟨e, he, by simp [hr, withinState]⟩, rfl⟩
        | left _ _ _ _ => rw [hr] at hw; simp [withinOut] at hw
        | fail => rw [hr] at hw; simp [withinOut] at hw
      · contradiction
    · split at h <;> simp at h
    · contradiction

theorem walkAll_left {f : F.C.F} {cs po : List Char} {E : List F.C.S} {s : F.C.S}
    {out rest : List Char} {m : F.L.Mode} (h : walkAll f cs po E = some (.left s out m rest)) :
    ∀ e ∈ E, ∃ s', F.key s' = F.key s ∧ walk1 f e cs po = .left s' out m rest := by
  unfold walkAll at h
  split at h
  · contradiction
  · split at h
    · split at h <;> simp at h
    · rename_i s0 out0 m0 rest0 h0
      split at h
      · rename_i hall
        simp only [Option.some.injEq, WAll.left.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        intro e he
        have hw := List.all_eq_true.mp hall e he
        cases hr : walk1 f e cs po with
        | left s' o m' r =>
          rw [hr] at hw
          simp only [leftSame, Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨⟨⟨hk, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨s', hk, rfl⟩
        | within _ _ => rw [hr] at hw; simp [leftSame] at hw
        | fail => rw [hr] at hw; simp [leftSame] at hw
      · contradiction
    · contradiction

theorem anLit_sound {cs : List Char} {a a1 : AState F} {ci} {ts : List F.L.Tok}
    (h : anLit (H := H) cs a = .ok (ci, ts, a1)) {w : List Char} {m : F.L.Mode} (hi : Inv a w m)
    (T : List F.L.Tok) :
    ∃ m', run F.L ⟨T, m⟩ cs = .ok ⟨(closeToks ci w ++ ts).reverse ++ T, m'⟩ ∧ Inv a1 w m' := by
  cases a with
  | conc m0 =>
    simp only [Inv] at hi
    subst hi
    simp only [anLit] at h
    split at h
    · rename_i st hst
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨st.mode, ?_, rfl⟩
      rw [run_toks hst T]
      simp [closeToks]
    · contradiction
  | pend E f pr po =>
    obtain ⟨e, he, rfl⟩ := hi
    simp only [anLit] at h
    split at h
    · rename_i E' out hw
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e', he', hwe⟩ := walkAll_within hw e he
      refine ⟨F.C.toMode e' f (out ++ w.reverse ++ pr), ?_, ⟨e', he', rfl⟩⟩
      rw [List.append_assoc, walk1_within hwe T (w.reverse ++ pr), ← List.append_assoc]
      simp [closeToks]
    · rename_i s out m rest hw
      split at h
      · rename_i st hst
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨s', hk, hwe⟩ := walkAll_left hw e he
        refine ⟨st.mode, ?_, rfl⟩
        rw [List.append_assoc, walk1_left hwe T (w.reverse ++ pr), run_toks hst]
        simp only [closeToks, List.cons_append, List.nil_append, List.reverse_cons,
          List.reverse_append, List.reverse_reverse, F.tok_key hk, List.append_assoc]
      · contradiction
    · contradiction

  | done => exact hi.elim

/-- **Soundness of the analysis**, from any state. -/
theorem an_sound (sem : HoleSem F H) : ∀ (t : Tmpl H) (top : Bool) (a a' : AState F)
    (sk : Skel F H), an sem top t a = .ok (sk, a') →
    ∀ (v : Val) (w : List Char) (m : F.L.Mode) (T : List F.L.Tok),
    AccV sem.acc t v → Inv a w m →
    ∃ st, run F.L ⟨T, m⟩ (render sem.enc t v) = .ok st ∧ Out a' (fill sem.read sk w v) T st := by
  intro t
  induction t with
  | nil =>
    intro top a a' sk h v w m T _ hi
    simp only [an] at h
    cases top with
    | true =>
      simp only [↓reduceIte] at h
      split at h
      · rename_i z hz
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨T, m⟩, rfl, finish_sound hz hi T⟩
      · contradiction
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨T, m⟩, rfl, ?_⟩
      cases a with
      | done => exact hi.elim
      | _ => exact ⟨by simp [fill], hi⟩
  | lit cs k ih =>
    intro top a a' sk h v w m T hv hi
    simp only [an] at h
    split at h
    · contradiction
    · rename_i ci ts a1 hl
      split at h
      · contradiction
      · rename_i sk' a2 hk
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m1, hrun1, hi1⟩ := anLit_sound hl hi T
        obtain ⟨st, hrun2, hout⟩ := ih top a1 a2 sk' hk v w m1 _ hv hi1
        refine ⟨st, ?_, ?_⟩
        · simp only [render]
          rw [run_append, hrun1]
          exact hrun2
        · rw [fill_wrapClose]
          simp only [fill, ← List.append_assoc]
          rw [out_prepend]
          exact hout
  | hole hh k ih =>
    intro top a a' sk h v w m T hv hi
    cases a with
    | pend => simp [an] at h
    | done => exact hi.elim
    | conc m0 =>
      simp only [Inv] at hi
      subst hi
      simp only [an] at h
      split at h
      · contradiction
      · rename_i s0 f A hrec
        split at h
        · contradiction
        · rename_i E hE
          split at h
          · contradiction
          · rename_i sk' a2 hk
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            match v, hv with
            | .str x v', ⟨hx, hv'⟩ =>
              have hm := F.C.recognize_ok hrec
              obtain ⟨e, he, hrun⟩ := sem.ok hE x hx T f A
              have hi1 : Inv (.pend E f A []) (sem.read hh x)
                  (F.C.toMode e f ((sem.read hh x).reverse ++ A)) :=
                ⟨e, he, by simp⟩
              obtain ⟨st, hrun2, hout⟩ := ih top _ a2 sk' hk v' (sem.read hh x) _ T hv' hi1
              refine ⟨st, ?_, hout⟩
              simp only [render]
              rw [run_append, hm, hrun]
              exact hrun2
  | rep j ne sep body k ihb ihk =>
    intro top a a' sk h v w m T hv hi
    match v, hv with
    | .rep items v', ⟨hitems, hv'⟩ =>
    simp only [an] at h
    split at h
    · contradiction
    · rename_i b0 a1 hb0
      split at h
      · contradiction
      · rename_i ci ts b hl
        split at h
        · contradiction
        · rename_i bL a1' hbL
          split at h
          · rename_i heq
            subst heq
            have hlive : a1' ≠ .done := by
              intro hd
              subst hd
              simp [anLit] at hl
            -- The separator, from the state after an item.
            have sep_ok : ∀ (w0 : List Char) (m0 : F.L.Mode) (T0 : List F.L.Tok), Inv a1' w0 m0 →
                ∃ mb, run F.L ⟨T0, m0⟩ sep =
                  .ok ⟨(fill sem.read (wrapClose ci (.toks ts .ret)) w0 .nil).1.reverse ++ T0, mb⟩ ∧
                  Inv b (fill sem.read (wrapClose ci (.toks ts .ret)) w0 .nil).2 mb := by
              intro w0 m0 T0 hi0
              obtain ⟨mb, hrun, hib⟩ := anLit_sound hl hi0 T0
              refine ⟨mb, ?_, ?_⟩
              · rw [hrun, fill_wrapClose]
                simp [fill]
              · rw [fill_wrapClose]
                simpa [fill] using hib
            -- An item after the first: back to the state after an item.
            have next_ok : ∀ (x : Val) (w0 : List Char) (m0 : F.L.Mode) (T0 : List F.L.Tok),
                AccV sem.acc body x → Inv b w0 m0 →
                ∃ m1, run F.L ⟨T0, m0⟩ (render sem.enc body x) =
                  .ok ⟨(fill sem.read bL w0 x).1.reverse ++ T0, m1⟩ ∧
                  Inv a1' (fill sem.read bL w0 x).2 m1 := by
              intro x w0 m0 T0 hx hi0
              obtain ⟨st, hrun, hout⟩ := ihb false b a1' bL hbL x w0 m0 T0 hx hi0
              rw [out_live hlive] at hout
              obtain ⟨st1, st2⟩ := st
              simp only at hout
              obtain ⟨rfl, hi2⟩ := hout
              exact ⟨st2, hrun, hi2⟩
            -- The items after the first.
            have loop : ∀ (xs : Val) (w0 : List Char) (m0 : F.L.Mode) (T0 : List F.L.Tok),
                AccList (AccV sem.acc body) false xs → Inv a1' w0 m0 →
                ∃ m1, run F.L ⟨T0, m0⟩ (renderRest (render sem.enc body) sep xs) =
                  .ok ⟨(fillRest (fill sem.read (wrapClose ci (.toks ts .ret))) (fill sem.read bL)
                    w0 xs).1.reverse ++ T0, m1⟩ ∧
                  Inv a1' (fillRest (fill sem.read (wrapClose ci (.toks ts .ret)))
                    (fill sem.read bL) w0 xs).2 m1 := by
              intro xs
              induction xs with
              | icons x rest _ ihr =>
                intro w0 m0 T0 hxs hi0
                obtain ⟨hx, hrest⟩ := hxs
                obtain ⟨mb, hrun1, hib⟩ := sep_ok w0 m0 T0 hi0
                obtain ⟨m1, hrun2, hi1⟩ := next_ok x _ mb _ hx hib
                obtain ⟨m2, hrun3, hi2⟩ := ihr _ m1 _ hrest hi1
                refine ⟨m2, ?_, ?_⟩
                · simp only [renderRest, fillRest]
                  rw [run_append, hrun1]
                  simp only
                  rw [run_append, hrun2]
                  simp only
                  rw [hrun3]
                  simp [List.append_assoc]
                · simpa [fillRest] using hi2
              | inil => intro w0 m0 T0 _ hi0; exact ⟨m0, rfl, hi0⟩
              | nil => intro _ _ _ h; simp [AccList] at h
              | str _ _ => intro _ _ _ h; simp [AccList] at h
              | rep _ _ => intro _ _ _ h; simp [AccList] at h
            split at h
            · contradiction
            · rename_i kN rN hkN
              -- A non-empty list.
              have hne : ∀ (kE : Skel F H) (x rest : Val), items = .icons x rest →
                  ∃ st, run F.L ⟨T, m⟩ (render sem.enc (.rep j ne sep body k) (.rep items v')) = .ok st ∧
                    Out rN (fill sem.read (.rep j b0 (wrapClose ci (.toks ts .ret)) bL kE kN) w
                      (.rep items v')) T st := by
                intro kE x rest hxr
                subst hxr
                obtain ⟨hx, hrest⟩ := hitems
                obtain ⟨st0, hrun0, hout0⟩ := ihb false a a1' b0 hb0 x w m T hx hi
                rw [out_live hlive] at hout0
                obtain ⟨t0, m0⟩ := st0
                simp only at hout0
                obtain ⟨rfl, hi0⟩ := hout0
                obtain ⟨m1, hrun1, hi1⟩ := loop rest _ m0 _ hrest hi0
                cases j with
                | true =>
                  simp only [↓reduceIte] at hkN
                  obtain ⟨st2, hrun2, hout2⟩ := ihk top a1' rN kN hkN v' _ m1 _ hv' hi1
                  refine ⟨st2, ?_, ?_⟩
                  · simp only [render, renderList, ↓reduceIte, List.append_nil, List.append_assoc]
                    rw [run_append, hrun0]
                    simp only
                    rw [run_append, hrun1]
                    exact hrun2
                  · simp only [fill, ↓reduceIte, List.nil_append]
                    rw [← List.append_assoc, out_prepend]
                    simpa [List.reverse_append, List.append_assoc] using hout2
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hkN
                  obtain ⟨mb, hrunb, hib⟩ := sep_ok _ m1 _ hi1
                  obtain ⟨st2, hrun2, hout2⟩ := ihk top b rN kN hkN v' _ mb _ hv' hib
                  refine ⟨st2, ?_, ?_⟩
                  · simp only [render, renderList, Bool.false_eq_true, ↓reduceIte,
                      List.append_assoc]
                    rw [run_append, hrun0]
                    simp only
                    rw [run_append, hrun1]
                    simp only
                    rw [run_append, hrunb]
                    exact hrun2
                  · simp only [fill, Bool.false_eq_true, ↓reduceIte]
                    rw [← List.append_assoc, ← List.append_assoc, out_prepend]
                    simpa [List.reverse_append, List.append_assoc] using hout2
              -- An empty list.
              have hempty : ∀ (kE : Skel F H) (rE : AState F), an sem top k a = .ok (kE, rE) →
                  items = .inil →
                  ∃ st, run F.L ⟨T, m⟩ (render sem.enc (.rep j ne sep body k) (.rep items v')) = .ok st ∧
                    Out rE (fill sem.read (.rep j b0 (wrapClose ci (.toks ts .ret)) bL kE kN) w
                      (.rep items v')) T st := by
                intro kE rE hkE hi'
                subst hi'
                obtain ⟨st, hrun, hout⟩ := ihk top a rE kE hkE v' w m T hv' hi
                exact ⟨st, by simpa [render, renderList] using hrun, by simpa [fill] using hout⟩
              split at h
              · rename_i hne'
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                cases items with
                | icons x rest => exact hne kN x rest rfl
                | inil => simp [AccList, hne'] at hitems
                | _ => simp [AccList] at hitems
              · split at h
                · contradiction
                · rename_i kE rE hkE
                  split at h
                  · rename_i hrE
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    cases items with
                    | icons x rest => exact hne kE x rest rfl
                    | inil => exact hrE ▸ hempty kE rE hkE rfl
                    | _ => simp [AccList] at hitems
                  · contradiction
          · contradiction

/-- **The main statement (R)**: if the analysis succeeds, then for all values the
guards let through, the text lexes to exactly the skeleton filled with the values as
read back. -/
theorem analyze_sound (sem : HoleSem F H) {t : Tmpl H} {A : Analysis F H}
    (h : analyze sem t = .ok A) {v : Val} (hv : AccV sem.acc t v) :
    lexList F.L (render sem.enc t v) = .ok (A.expected sem.read v) := by
  unfold analyze at h
  split at h
  · contradiction
  · rename_i sk a hsk
    split at h
    · rename_i ha
      subst ha
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨st, hrun, hout⟩ := an_sound sem t true _ _ sk hsk v [] F.L.init [] hv rfl
      unfold lexList
      rw [hrun]
      simpa [Out, Analysis.expected] using hout
    · contradiction

end Nonject.Fmt
