import Nonject.Fmt.Template
import Nonject.Fmt.TemplateText

/-!
# Site specifications and verdicts

A `SiteSpec` describes one place where a program builds text: the consumer's format
(a building block such as `Fmt.Py.split ','` or `Fmt.Coreutils.lines`), and the
template as a list of `Part`s: constant text, holes with their guards, and
repetitions (`join`, `terminated`).

`SiteSpec.verdict` analyses the template. It returns

* `proved`: (R) holds (`SiteSpec.verdict_sound`), and for every repetition the
  number of items is visible in the token sequence (an empty list cannot be
  confused with a list of one empty item);
* `counterexample`: values whose text the consumer reads with a different
  structure than the placeholders';
* `notProved`: with the reason.
-/

namespace Nonject.Fmt

open Nonject.Core Lexer

/-- A part of a template. -/
inductive Part where
  | lit (s : String)
  | hole (g : Guard)
  /-- Items separated by `sep`: `",".join(items)`. `nonEmpty`: the program never writes
  an empty list. -/
  | join (sep : String) (body : List Part) (nonEmpty : Bool := false)
  /-- Items each followed by `sep`: one line per item. -/
  | terminated (sep : String) (body : List Part)
  /-- Text of another language, built by `body`, written as one value with guard `g`:
  the token's content is read by `fmt`. With `g = .raw` (written as it is), the outer
  layer sees only texts `body` can write (`nestGuard`). -/
  | nest (fmt : Format) (body : List Part) (g : Guard)
  /-- A value whose token is passed on to a consumer that is not modelled, with the
  reason (a visible decision for review). -/
  | opaque (g : Guard) (reason : String)

instance : Coe String Part := ⟨.lit⟩

/-- What a hole is for. -/
inductive Role where
  | plain
  /-- The value is the text of a nested site. -/
  | nest
  | opaque (reason : String)
  deriving Repr, DecidableEq

/-- A hole: its guard, its number in the order of the template (from 0), its role. -/
structure Hole where
  idx : Nat
  guard : Guard
  role : Role := .plain
  deriving Repr

/-- The guard of a nested site's hole in the outer template. A nested site written as it
is (`.raw`) writes only texts its template can write: the outer layer sees those, as
values that `Tmpl.textRegex` of the inner template matches (`nest_raw_accepted`).
Without that, any text would have to be safe in the outer layer. -/
def nestGuard (g : Guard) (body : Tmpl Hole) : Guard :=
  match g with
  | .raw => .regex (body.textRegex fun h => h.guard.outRegex)
  | g => g

mutual
def Part.toTmpl : Part → Nat → Tmpl Hole → Tmpl Hole × Nat
  | .lit s, n, k => (.lit s.toList k, n)
  | .hole g, n, k => (.hole ⟨n, g, .plain⟩ k, n + 1)
  | .join sep body ne, n, k =>
    let (b, n') := Parts.toTmpl body n .nil
    (.rep true ne sep.toList b k, n')
  | .terminated sep body, n, k =>
    let (b, n') := Parts.toTmpl body n .nil
    (.rep false false sep.toList b k, n')
  | .nest _ body g, n, k => (.hole ⟨n, nestGuard g (Parts.toTmpl body 0 .nil).1, .nest⟩ k, n + 1)
  | .opaque g r, n, k => (.hole ⟨n, g, .opaque r⟩ k, n + 1)

def Parts.toTmpl : List Part → Nat → Tmpl Hole → Tmpl Hole × Nat
  | [], n, k => (k, n)
  | p :: ps, n, k =>
    -- The holes are numbered from left to right: number `p` first.
    let (_, n1) := p.toTmpl n .nil
    let (rest, n2) := Parts.toTmpl ps n1 k
    let (t, _) := p.toTmpl n rest
    (t, n2)
end

/-- A nested site: the hole's number, the inner format, the inner template. -/
structure Nested where
  hole : Nat
  fmt : Format
  body : List Part

mutual
/-- The nested sites, numbered as `toTmpl` numbers the holes. -/
def Part.nests : Part → Nat → List Nested × Nat
  | .lit _, n => ([], n)
  | .hole _, n => ([], n + 1)
  | .join _ body _, n => Parts.nests body n
  | .terminated _ body, n => Parts.nests body n
  | .nest fmt body _, n => ([⟨n, fmt, body⟩], n + 1)
  | .opaque _ _, n => ([], n + 1)

def Parts.nests : List Part → Nat → List Nested × Nat
  | [], n => ([], n)
  | p :: ps, n =>
    let (a, n1) := p.nests n
    let (b, n2) := Parts.nests ps n1
    (a ++ b, n2)
end

/-- How the consumer model was chosen. -/
inductive Contract where
  /-- From the consumer's code, or the target system. -/
  | modelled
  /-- No consumer is visible; the format is an assumption, stated in the report. -/
  | assumed (why : String)
  /-- No consumer is visible and no format is assumed: no contract. -/
  | none (why : String)
  deriving Repr, DecidableEq

/-- One site of a program. -/
structure SiteSpec where
  /-- A name for the report, for example the function and file it models. -/
  name : String
  /-- The consumer's format. -/
  fmt : Format
  /-- The template. -/
  parts : List Part
  contract : Contract := .modelled
  /-- For the inner site of a nested token: the codec with which the outer layer
  reads the text back. The consumer sees the text through it. -/
  through : Option Codec := none

/-- The guards as the analysis sees them. -/
def guardSem (F : Format) : HoleSem F Hole where
  enc h := h.guard.encode
  read h := h.guard.read
  acc h := h.guard.Accepts F.C
  ends h s0 :=
    if (F.nestOnly s0).isSome && h.role != .nest then none
    else (h.guard.endsAt F.C s0).map List.eraseDups
  ok {h s0 E} hE v hv T f a := by
    split at hE
    · contradiction
    cases he : h.guard.endsAt F.C s0 with
    | none => simp [he] at hE
    | some E0 =>
      simp only [he, Option.map_some, Option.some.injEq] at hE
      subst hE
      obtain ⟨e, hmem, hrun⟩ := Guard.endsAt_sound he v hv T f a
      exact ⟨e, by simpa using hmem, hrun⟩

/-- The holes of a template, in order. -/
def holesOf : Tmpl Hole → List Hole
  | .nil => []
  | .lit _ k => holesOf k
  | .hole h k => h :: holesOf k
  | .rep _ _ _ body k => holesOf body ++ holesOf k

/-! ## A template seen through an outer layer -/

/-- The template as an outer layer that reads back each character with `o` sees it. -/
def Tmpl.through (o : Codec) : Tmpl Hole → Tmpl Hole
  | .nil => .nil
  | .lit cs k => .lit (o.decodeAs cs) (Tmpl.through o k)
  | .hole h k => .hole { h with guard := h.guard.through o } (Tmpl.through o k)
  | .rep j ne sep body k => .rep j ne (o.decodeAs sep) (Tmpl.through o body) (Tmpl.through o k)

section Through

variable (F : Format) (o : Codec)

theorem accList_through {p q : Val → Prop} (hpq : ∀ x, p x → q x) :
    ∀ (ne : Bool) (xs : Val), AccList p ne xs → AccList q ne xs
  | _, .inil, h => h
  | _, .icons x rest, ⟨hx, hr⟩ => ⟨hpq x hx, accList_through hpq false rest hr⟩
  | _, .nil, h => h
  | _, .str _ _, h => h
  | _, .rep _ _, h => h

theorem accV_through : ∀ (t : Tmpl Hole) (v : Val),
    AccV (guardSem F).acc t v → AccV (guardSem F).acc (t.through o) v
  | .nil, .nil, _ => trivial
  | .lit _ k, v, h => accV_through k v h
  | .hole h k, .str x v, ⟨hx, hv⟩ =>
    ⟨(Guard.accepts_through o h.guard F.C x).mpr hx, accV_through k v hv⟩
  | .rep _ ne _ body k, .rep items v, ⟨hi, hv⟩ =>
    ⟨accList_through (fun x hx => accV_through body x hx) ne items hi, accV_through k v hv⟩
  | .nil, .str _ _, h => h.elim
  | .nil, .rep _ _, h => h.elim
  | .nil, .inil, h => h.elim
  | .nil, .icons _ _, h => h.elim
  | .hole _ _, .nil, h => h.elim
  | .hole _ _, .rep _ _, h => h.elim
  | .hole _ _, .inil, h => h.elim
  | .hole _ _, .icons _ _, h => h.elim
  | .rep .., .nil, h => h.elim
  | .rep .., .str _ _, h => h.elim
  | .rep .., .inil, h => h.elim
  | .rep .., .icons _ _, h => h.elim

theorem renderRest_through {f g : Val → List Char} {p : Val → Prop}
    (hfg : ∀ x, p x → g x = o.decodeAs (f x)) (sep : List Char) :
    ∀ (xs : Val), AccList p false xs →
      renderRest g (o.decodeAs sep) xs = o.decodeAs (renderRest f sep xs)
  | .icons x rest, ⟨hx, hr⟩ => by
    simp only [renderRest, Guard.decodeAs_append, hfg x hx, renderRest_through hfg sep rest hr]
  | .inil, _ => rfl
  | .nil, h => h.elim
  | .str _ _, h => h.elim
  | .rep _ _, h => h.elim

/-- Seen through `o`, the template writes the text it writes, read back by `o`. -/
theorem render_through : ∀ (t : Tmpl Hole) (v : Val), AccV (guardSem F).acc t v →
    render (guardSem F).enc (t.through o) v = o.decodeAs (render (guardSem F).enc t v)
  | .nil, .nil, _ => rfl
  | .lit cs k, v, h => by
    simp only [Tmpl.through, render, Guard.decodeAs_append, render_through k v h]
  | .hole hh k, .str x v, ⟨hx, hv⟩ => by
    simp only [Tmpl.through, render, Guard.decodeAs_append, render_through k v hv]
    show (hh.guard.through o).encode x ++ _ = _
    rw [Guard.encode_through o hh.guard hx.2]
    rfl
  | .rep j ne sep body k, .rep items v, ⟨hi, hv⟩ => by
    simp only [Tmpl.through, render, Guard.decodeAs_append, render_through k v hv]
    congr 1
    cases items with
    | icons x rest =>
      obtain ⟨hx, hr⟩ := hi
      simp only [renderList, Guard.decodeAs_append, render_through body x hx,
        renderRest_through o (fun y hy => render_through body y hy) sep rest hr]
      cases j <;> rfl
    | inil => rfl
    | nil => exact hi.elim
    | str _ _ => exact hi.elim
    | rep _ _ => exact hi.elim
  | .nil, .str _ _, h => h.elim
  | .nil, .rep _ _, h => h.elim
  | .nil, .inil, h => h.elim
  | .nil, .icons _ _, h => h.elim
  | .hole _ _, .nil, h => h.elim
  | .hole _ _, .rep _ _, h => h.elim
  | .hole _ _, .inil, h => h.elim
  | .hole _ _, .icons _ _, h => h.elim
  | .rep .., .nil, h => h.elim
  | .rep .., .str _ _, h => h.elim
  | .rep .., .inil, h => h.elim
  | .rep .., .icons _ _, h => h.elim

end Through

namespace SiteSpec

variable (s : SiteSpec)

/-- The template as the program writes it. -/
def plainTmpl : Tmpl Hole := (Parts.toTmpl s.parts 0 .nil).1

/-- The template as the consumer sees it. -/
def tmpl : Tmpl Hole :=
  match s.through with
  | none => s.plainTmpl
  | some o => s.plainTmpl.through o

def holeCount : Nat := (Parts.toTmpl s.parts 0 .nil).2

/-- The holes' guards, by hole number, as the program applies them. -/
def guards : List Guard := (holesOf s.plainTmpl).map (·.guard)

def nests : List Nested := (Parts.nests s.parts 0).1

def render (v : Val) : List Char := Fmt.render (guardSem s.fmt).enc s.tmpl v

/-- The text the program writes. -/
def plainText (v : Val) : List Char := Fmt.render (guardSem s.fmt).enc s.plainTmpl v

/-- Values the guards let through. -/
def Accepted (v : Val) : Prop := AccV (guardSem s.fmt).acc s.tmpl v

/-- The tokens of the text for the values. -/
def lexOf (v : Val) : Except s.fmt.L.Err (List s.fmt.L.Tok) := lexList s.fmt.L (s.render v)

/-! ## Values for reports and counterexamples -/

/-- Values for the template: `pick h` for each hole, `n` items for each repetition. -/
def valsFor (pick : Hole → List Char) (n : Nat) : Tmpl Hole → Val
  | .nil => .nil
  | .lit _ k => valsFor pick n k
  | .hole h k => .str (pick h) (valsFor pick n k)
  | .rep _ _ _ body k =>
    .rep ((List.replicate n (valsFor pick n body)).foldr .icons .inil) (valsFor pick n k)

/-- The same, with the repetition number `r` (counted from the left) given `n'` items. -/
def valsVary (pick : Hole → List Char) (n : Nat) (r n' : Nat) : Tmpl Hole → Nat → Val × Nat
  | .nil, i => (.nil, i)
  | .lit _ k, i => valsVary pick n r n' k i
  | .hole h k, i => let (v, i') := valsVary pick n r n' k i; (.str (pick h) v, i')
  | .rep _ _ _ body k, i =>
    let cnt := if i = r then n' else n
    let (bv, i1) := valsVary pick n r n' body (i + 1)
    let (kv, i2) := valsVary pick n r n' k i1
    (.rep ((List.replicate cnt bv).foldr .icons .inil) kv, i2)

def repCount : Tmpl Hole → Nat
  | .nil => 0
  | .lit _ k => repCount k
  | .hole _ k => repCount k
  | .rep _ _ _ body k => 1 + repCount body + repCount k

def nonEmptyFlags : Tmpl Hole → List Bool
  | .nil => []
  | .lit _ k => nonEmptyFlags k
  | .hole _ k => nonEmptyFlags k
  | .rep _ ne _ body k => ne :: (nonEmptyFlags body ++ nonEmptyFlags k)

/-- Candidates for a harmless value. -/
def sampleCands (F : Format) : List (List Char) :=
  [F.sample.toList, "a".toList, "1".toList, "x".toList, "ab".toList, [], "0".toList]

/-- A value the guard accepts, for the holes not under attack. -/
def sampleFor (F : Format) (g : Guard) : List Char :=
  let ok (v : List Char) := (g.branchFor v).isSome && v.all F.C.valid
  (((sampleCands F).find? ok).orElse fun _ => ((sampleCands F).map g.fitValue).find? ok).getD
    F.sample.toList

mutual
/-- A text the program writes for the parts, with `pick g` as the value of each hole
with guard `g` and one item in each repetition; none if a guard rejects its value. For
the value of a nested site in the counterexample search: a text the inner site writes. -/
def textWith (pick : Guard → List Char) : List Part → Option (List Char)
  | [] => some []
  | p :: ps =>
    match partText pick p, textWith pick ps with
    | some a, some b => some (a ++ b)
    | _, _ => none

def partText (pick : Guard → List Char) : Part → Option (List Char)
  | .lit s => some s.toList
  | .hole g | .opaque g _ =>
    let v := pick g
    if (g.branchFor v).isSome then some (g.encode v) else none
  | .join _ body _ => textWith pick body
  | .terminated sep body => (textWith pick body).map (· ++ sep.toList)
  | .nest _ body g =>
    match textWith pick body with
    | some t => if (g.branchFor t).isSome then some (g.encode t) else none
    | none => none
end

/-- A value for a hole the guard lets through, made from `v` (see `Guard.fitValue`),
else a sample. -/
def fitFor (F : Format) (g : Guard) (v : List Char) : List Char :=
  let w := g.fitValue v
  if (g.branchFor w).isSome then w else sampleFor F g

/-- A second harmless value, different from the first if possible. -/
def sample2For (F : Format) (g : Guard) : List Char :=
  let s1 := sampleFor F g
  ((sampleCands F).find? fun v => v ≠ s1 && (g.branchFor v).isSome && v.all F.C.valid).getD s1

/-! ## The verdict -/

/-- A concrete counterexample. -/
structure Counterexample (F : Format) where
  hole : Nat
  value : List Char
  text : List Char
  outcome : Except F.L.Err (List F.L.Tok)
  /-- The tokens of the same text with harmless values. -/
  intended : List F.L.Tok
  /-- The harmless values and the values with the attack, of the same form: the
  evidence for `SiteSpec.not_sound_of_refutes`. -/
  base : Val := .nil
  attack : Val := .nil

inductive Verdict (F : Format) where
  | proved (A : Analysis F Hole)
  | counterexample (cx : Counterexample F)
  | notProved (reason : String)
  /-- What a token's content means is not known: no model of its consumer. -/
  | noContract (reason : String)
  /-- The inner site of a nested hole has a counterexample. -/
  | innerCounterexample (hole : Nat) (detail : String)

/-- Whether a verdict is `proved`. -/
def Verdict.isProved {F : Format} : Verdict F → Bool
  | .proved _ => true
  | _ => false

theorem Verdict.exists_of_isProved {F : Format} {v : Verdict F} (h : v.isProved = true) :
    ∃ A, v = .proved A := by
  cases v with
  | proved A => exact ⟨A, rfl⟩
  | _ => simp [Verdict.isProved] at h

/-- A verdict, without its format. -/
inductive Outcome where
  | proved
  | counterexample (detail : String)
  | notProved (reason : String)
  | noContract (reason : String)

/-- The kind of token each hole's value ends up in, from the skeleton. -/
def Skel.firstClose {F : Format} : Skel F Hole → Option F.K
  | .ret => none
  | .toks _ k => Skel.firstClose k
  | .close s _ _ _ _ => some (F.key s)
  | .take _ _ => none
  | .rep _ b0 _ _ kE _ => Skel.firstClose b0 <|> Skel.firstClose kE
  | .fin (.close s _ _ _) => some (F.key s)
  | .fin (.toks _) => none

/-- Whether the token each hole's value ends up in has no constant content, other than the
text that closes every token of its kind (`Format.closing`). -/
def Skel.firstCloseBare {F : Format} : Skel F Hole → Option Bool
  | .ret => none
  | .toks _ k => Skel.firstCloseBare k
  | .close s _ pr po _ => some (pr.isEmpty && po.reverse == F.closing (F.key s))
  | .take _ _ => none
  | .rep _ b0 _ _ kE _ => Skel.firstCloseBare b0 <|> Skel.firstCloseBare kE
  | .fin (.close s _ pr po) => some (pr.isEmpty && po.reverse == F.closing (F.key s))
  | .fin (.toks _) => none

/-- The holes whose token has constant content besides the value. -/
def Skel.notBare {F : Format} : Skel F Hole → List Hole
  | .ret => []
  | .toks _ k => Skel.notBare k
  | .close _ _ _ _ k => Skel.notBare k
  | .take h k => (if Skel.firstCloseBare k = some false then [h] else []) ++ Skel.notBare k
  | .rep _ b0 _ bL kE kN =>
    Skel.notBare b0 ++ Skel.notBare bL ++ Skel.notBare kE ++ Skel.notBare kN
  | .fin _ => []

def Skel.holeKeys {F : Format} : Skel F Hole → List (Hole × F.K)
  | .ret => []
  | .toks _ k => Skel.holeKeys k
  | .close _ _ _ _ k => Skel.holeKeys k
  | .take h k => ((Skel.firstClose k).map fun key => (h, key)).toList ++ Skel.holeKeys k
  | .rep _ b0 _ bL kE kN =>
    Skel.holeKeys b0 ++ Skel.holeKeys bL ++ Skel.holeKeys kE ++ Skel.holeKeys kN
  | .fin _ => []

def describe : AErr s.fmt Hole → String
  | .lex e => s!"the constant text cannot be lexed: {s.fmt.errText e}"
  | .holeContext h msg => s!"hole {h.idx}: {msg}"
  | .notSafe h s0 =>
    match s.fmt.nestOnly s0, h.role with
    | some why, .plain | some why, .opaque _ => s!"hole {h.idx}: {why}"
    | _, _ => s!"hole {h.idx}: the guard is not proved safe here"
  | .afterHole msg => s!"after a hole: {msg}"
  | .rep msg => s!"repetition: {msg}"
  | .finish msg => s!"at the end: {msg}"

/-- Attack values for a hole, built from the format's lexer: the format's own attacks,
every character some state treats specially, alone and inside text, every pair of
them (for up to 24 such characters), and the empty value. -/
def attackValues (F : Format) (extra : List Char) : List (List Char) :=
  let cs := (extra ++ F.attackChars).eraseDups
  let pairs := if cs.length ≤ 24 then cs.flatMap fun a => cs.map fun b => ['x', a, b, 'x'] else []
  F.attacks.map String.toList ++ cs.map (fun c => [c]) ++ cs.map (fun c => ['x', c, 'x']) ++
    pairs ++ [[]]

/-- Values for a guard that drops characters: a value of such characters alone is written
as nothing, which may be another structure than a value (an empty last field). -/
def droppedValues (g : Guard) : List (List Char) :=
  let cs := (g.bs.flatMap fun b => b.codec.keys.filter fun c => (b.codec.apply c).isEmpty).eraseDups
  (cs.take 8).flatMap fun c => [[c], ['x', c, 'x']]

/-- Values for a guard that rewrites texts: each text it replaces. -/
def rewrittenValues (g : Guard) : List (List Char) :=
  (g.rules.take 8).flatMap fun (a, _) => [a, ['x'] ++ a ++ ['x']]

/-- Positions where the tokens of two lexings differ. -/
def diffPositions {F : Format} (a b : List F.L.Tok) : List Nat :=
  ((a.zip b).zipIdx.filter fun ((x, y), _) => x ≠ y).map (·.2)

/-- `out` has the structure of `base`: same length, equal tokens except at the
positions where harmless values differ (`free`), and there tokens of the same kind. -/
def sameStructure {F : Format} (base : List F.L.Tok) (free : List Nat)
    (out : Except F.L.Err (List F.L.Tok)) : Bool :=
  match out with
  | .ok toks => toks.length == base.length &&
      ((toks.zip base).zipIdx.all fun ((x, y), i) =>
        x == y || (free.contains i && F.shape x == F.shape y))
  | .error _ => false

/-- The tokens, as the consumer's parser sees them. -/
def parsed (s : SiteSpec) (v : Val) : Except s.fmt.L.Err (List s.fmt.L.Tok) :=
  (s.lexOf v).map s.fmt.normalize

/-- Search a counterexample on hole `i`, with `n` items per repetition. -/
def searchHole (i : Nat) (n : Nat) : Option (Counterexample s.fmt) :=
  let F := s.fmt
  match bases n with
  | some (vb, bt, at') =>
    let free := diffPositions bt at'
    let g := ((holesOf s.tmpl).find? (·.idx = i)).map (·.guard)
    let found := (attackValues F [] ++ (g.map fun g => droppedValues g ++ rewrittenValues g).getD []).filterMap fun a =>
      -- A nested site's value: the text of the inner site with the attack in its holes.
      -- A validator's: the attack inside a value it lets through, if it rejects the
      -- attack.
      let a := match nestText i a, g with
        | some t, _ => t
        | none, some g => g.fitValue a
        | none, none => a
      if !a.all F.C.valid then none else
      let v := valsFor (fun h => if h.idx = i then a else sampleOf h) n s.tmpl
      -- Only values the program lets through.
      if !(guardAccepts s.tmpl v) then none else
      let out := s.parsed v
      if sameStructure bt free out then none
      else some { hole := i, value := a, text := s.render v, outcome := out, intended := bt,
                  base := vb, attack := v }
    match found.find? (fun cx => match cx.outcome with
        | .ok toks => toks.any F.marker
        | .error _ => false) with
    | some cx => some cx
    | none => found.head?
  | none => none
where
  /-- Harmless values for every hole, and a second set, such that both texts lex: the
  first pair of candidates that works (a value that fits one place, `a` in a word, may
  not fit another, a number). -/
  bases (n : Nat) : Option (Val × List s.fmt.L.Tok × List s.fmt.L.Tok) :=
    let F := s.fmt
    let cands (h : Hole) : List (List Char) :=
      (((sampleCands F).filterMap fun v => if h.role = .nest then nestText h.idx v else some v).filter
        fun v => (h.guard.branchFor v).isSome && v.all F.C.valid).eraseDups
    -- The first set takes candidate `k1` of each hole; the second takes `k2`, and for
    -- every hole with two candidates or more a different one than the first set: the
    -- positions where the two token lists differ are the holes' own.
    let pick (k : Nat) (h : Hole) : List Char :=
      let cs := cands h
      if cs.isEmpty then sampleOf h else cs.getD (k % cs.length) []
    let pick2 (k1 k2 : Nat) (h : Hole) : List Char :=
      let cs := cands h
      if cs.isEmpty then sampleOf h else
      let i := if k2 % cs.length = k1 % cs.length then (k1 + 1) % cs.length else k2 % cs.length
      cs.getD i []
    let ks := List.range (sampleCands F).length
    (ks.flatMap fun k1 => (ks.filter (· != k1)).map fun k2 => (k1, k2)).findSome? fun (k1, k2) =>
      let vb := valsFor (fun h => pick k1 h) n s.tmpl
      match s.parsed vb, s.parsed (valsFor (fun h => pick2 k1 k2 h) n s.tmpl) with
      | .ok bt, .ok at' => some (vb, bt, at')
      | _, _ => none
  /-- The text of the nested site at hole `i`, with values made from `v` in its holes. -/
  nestText (i : Nat) (v : List Char) : Option (List Char) :=
    (s.nests.find? (·.hole == i)).bind fun n => textWith (fun g => fitFor s.fmt g v) n.body
  /-- A harmless value for a hole: for a nested site, a text of the inner site. -/
  sampleOf (h : Hole) : List Char :=
    match (if h.role = .nest then nestText h.idx s.fmt.sample.toList else none) with
    | some t => if (h.guard.branchFor t).isSome then t else sampleFor s.fmt h.guard
    | none => sampleFor s.fmt h.guard
  /-- Whether the guards let the values through (decidable form of `Accepted`). -/
  guardAccepts : Tmpl Hole → Val → Bool
    | .nil, .nil => true
    | .lit _ k, v => guardAccepts k v
    | .hole h k, .str x v => (h.guard.branchFor x).isSome && x.all s.fmt.C.valid && guardAccepts k v
    | .rep _ _ _ body k, .rep items v => itemsOk (guardAccepts body) items && guardAccepts k v
    | _, _ => false
  -- Structural recursion on the template (not a mutual block, which would be compiled
  -- by well-founded recursion), so that the kernel can evaluate it.
  termination_by structural t _ => t
  itemsOk (ok : Val → Bool) : Val → Bool
    | .inil => true
    | .icons x rest => ok x && itemsOk ok rest
    | _ => false

/-- Search a counterexample on every hole; one with a marker token if there is one. -/
def search : Option (Counterexample s.fmt) :=
  let all := ((List.range s.holeCount).flatMap fun i => [(i, 1), (i, 2)]).filterMap
    fun (i, n) => s.searchHole i n
  let marked := all.find? fun cx => match cx.outcome with
    | .ok toks => toks.any s.fmt.marker
    | .error _ => false
  marked <|> all.head?

/-- A repetition whose number of items cannot be told from the tokens. -/
def ambiguousRep (A : Analysis s.fmt Hole) : Option Nat :=
  let read := (guardSem s.fmt).read
  -- Harmless values, and the empty value where the guard lets it through.
  let picks : List (Hole → List Char) := [fun h => sampleFor s.fmt h.guard,
    fun h => if (h.guard.branchFor []).isSome then [] else sampleFor s.fmt h.guard]
  let flags := nonEmptyFlags s.tmpl
  (List.range (repCount s.tmpl)).find? fun r => picks.any fun pick =>
    let len (n' : Nat) := (A.expected read (valsVary pick 1 r n' s.tmpl 0).1).length
    let ne := flags.getD r false
    (!ne && len 0 == len 1) || len 1 == len 2

def describeCx {F : Format} (cx : Counterexample F) : String :=
  let toks (ts : List F.L.Tok) := if ts.isEmpty then "(no tokens)" else " ".intercalate (ts.map F.tokText)
  let out := match cx.outcome with
    | .ok ts => toks ts
    | .error e => s!"lexer error: {F.errText e}"
  s!"hole {cx.hole}, value {repr (String.ofList cx.value)}: text {repr (String.ofList cx.text)} lexes to {out}, expected {toks cx.intended}"

/-- The verdict's status, as `lake exe check` reports it. -/
def Verdict.status {F : Format} : Verdict F → String
  | .proved _ => "proved"
  | .counterexample _ | .innerCounterexample .. => "counterexample"
  | .notProved _ => "not-proved"
  | .noContract _ => "no-contract"

def Verdict.outcome {F : Format} : Verdict F → Outcome
  | .proved _ => .proved
  | .counterexample cx => .counterexample (describeCx cx)
  | .notProved r => .notProved r
  | .noContract r => .noContract r
  | .innerCounterexample i d => .counterexample s!"inner site of hole {i}: {d}"

/-- Why a site whose template is safe is still not proved. -/
inductive Problem where
  | notProved (reason : String)
  | noContract (reason : String)
  | innerCx (hole : Nat) (detail : String)

/-- The inner site of a nested hole: the body, seen through the outer guard's codec. -/
def innerSite (n : Nested) (k : Codec) : SiteSpec :=
  { name := s!"{s.name}, inner site of hole {n.hole}", fmt := n.fmt, parts := n.body,
    through := some k }

/-- The checks after the analysis: declared inner languages and nested sites. -/
def problem (A : Analysis s.fmt Hole) (inner : SiteSpec → Outcome) : Option Problem :=
  let roles := (Skel.holeKeys A.skel).findSome? fun (h, key) =>
    if s.fmt.code key then some (Problem.notProved
      s!"hole {h.idx}: the value would be part of a token that is code of {s.fmt.name} (an identifier or keyword); write one fixed text per allowed name instead") else
    match s.fmt.nested key, h.role with
    | some (lang, _), .plain => some (Problem.noContract
        s!"hole {h.idx}: the content of this token is read as {lang}; model the inner site (Part.nest) or mark the value opaque with a reason")
    | some (lang, true), .opaque _ => some (Problem.notProved
        s!"hole {h.idx}: the content of this token is {lang} code; it may not stay opaque")
    | _, _ => none
  let whole := (Skel.notBare A.skel).findSome? fun h =>
    if h.role = .nest then some (Problem.notProved
      s!"hole {h.idx}: a nested site must be all of its token's content; put the constant text of the token into the nested site")
    else none
  let nested := s.nests.findSome? fun n =>
    match (s.guards[n.hole]?).bind Guard.codec? with
    | none => some (Problem.notProved
        s!"hole {n.hole}: the guard rewrites the text first, or its branches read it back differently; a nested site needs one codec for the whole text")
    | some k =>
      match inner (s.innerSite n k) with
      | .proved => none
      | .counterexample d => some (.innerCx n.hole d)
      | .notProved r => some (.notProved s!"inner site of hole {n.hole}: {r}")
      | .noContract r => some (.noContract s!"inner site of hole {n.hole}: {r}")
  roles <|> whole <|> nested

end SiteSpec

/-- The verdict, with a bound on the depth of nesting. -/
def SiteSpec.verdictN : Nat → (s : SiteSpec) → Verdict s.fmt
  | 0, _ => .notProved "nested too deep (more than 16 levels)"
  | n + 1, s =>
    match s.contract with
    | .none why => .noContract why
    | _ =>
      match analyze (guardSem s.fmt) s.tmpl with
      | .ok A =>
        match s.ambiguousRep A with
        | some r => .notProved s!"repetition {r}: the number of items is not visible in the tokens (an empty list may read like a list of one empty item); declare the list non-empty or reject empty items"
        | none =>
          match s.problem A (fun i => (SiteSpec.verdictN n i).outcome) with
          | none => .proved A
          | some (.notProved r) => .notProved r
          | some (.noContract r) => .noContract r
          | some (.innerCx i d) => .innerCounterexample i d
      | .error e =>
        match s.search with
        | some cx => .counterexample cx
        | none => .notProved (s.describe e)

namespace SiteSpec

variable (s : SiteSpec)

/-- The verdict on a site. -/
def verdict : Verdict s.fmt := s.verdictN 16

/-- The constant text of a template. -/
def litChars : Tmpl Hole → List Char
  | .nil => []
  | .lit cs k => cs ++ litChars k
  | .hole _ k => litChars k
  | .rep _ _ sep body k => sep ++ litChars body ++ litChars k

/-- Lint hints for a site whose consumer is not modelled (`contract` is `assumed` or
`none`): characters of the constant text, probably separators, that a value may
contain as well. A hint, never a proof. -/
def hints : List String :=
  match s.contract with
  | .modelled => []
  | _ =>
    let seps := (litChars s.plainTmpl).eraseDups.filter fun c => !c.isAlphanum
    (holesOf s.plainTmpl).flatMap fun h =>
      (seps.filter fun c => (h.guard.branchFor ['a', c, 'a']).isSome || (h.guard.branchFor [c]).isSome).map
        fun c => s!"hole {h.idx}: the value may contain {repr c}, which also occurs in the constant text (a separator?)"

theorem verdictN_proved {n : Nat} {A : Analysis s.fmt Hole} (h : s.verdictN n = .proved A) :
    analyze (guardSem s.fmt) s.tmpl = .ok A := by
  cases n with
  | zero => simp [verdictN] at h
  | succ n =>
    simp only [verdictN] at h
    split at h
    · contradiction
    · split at h
      · rename_i A' hA
        split at h
        · contradiction
        · split at h
          · simp only [Verdict.proved.injEq] at h
            subst h
            exact hA
          all_goals contradiction
      · split at h <;> contradiction

/-- **A `proved` verdict means (R)**: for all values the guards let through, the text
lexes to the skeleton filled with the values (as read back). -/
theorem verdict_sound {A : Analysis s.fmt Hole} (h : s.verdict = .proved A) {v : Val}
    (hv : s.Accepted v) : s.lexOf v = .ok (A.expected (guardSem s.fmt).read v) :=
  analyze_sound (guardSem s.fmt) (s.verdictN_proved h) hv

/-- **(R) for a site**, as a statement: there is one skeleton such that for all values
the guards let through, the text lexes to that skeleton filled with the values (as read
back). -/
def Sound : Prop :=
  ∃ A : Analysis s.fmt Hole, ∀ v, s.Accepted v → s.lexOf v = .ok (A.expected (guardSem s.fmt).read v)

/-- (R) for what the consumer's parser makes of the tokens (`Format.normalize`): there is
one skeleton such that for all values the guards let through, the *normalised* tokens are
that skeleton filled with the values.

Neither property implies the other. A reader that drops empty cells gives a row whose
cell is empty fewer cells: its tokens follow a skeleton, its result does not. With
`normalize = id` the two are the same (`soundNorm_iff_sound`); in general `Sound` gives
`SoundNorm` if a normalised skeleton is a skeleton (`Sound.soundNorm`). -/
def SoundNorm : Prop :=
  ∃ A : Analysis s.fmt Hole, ∀ v, s.Accepted v →
    s.parsed v = .ok (A.expected (guardSem s.fmt).read v)

variable {s} in
theorem Sound.soundNorm (h : s.Sound)
    (hn : ∀ A : Analysis s.fmt Hole, ∃ B : Analysis s.fmt Hole, ∀ v, s.Accepted v →
      s.fmt.normalize (A.expected (guardSem s.fmt).read v) =
        B.expected (guardSem s.fmt).read v) : s.SoundNorm := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := hn A
  refine ⟨B, fun v hv => ?_⟩
  rw [parsed, hA v hv, ← hB v hv]
  rfl

theorem soundNorm_iff_sound (hn : ∀ ts, s.fmt.normalize ts = ts) : s.SoundNorm ↔ s.Sound := by
  have h : ∀ v, s.parsed v = s.lexOf v := fun v => by
    unfold parsed
    cases s.lexOf v with
    | ok ts => exact congrArg Except.ok (hn ts)
    | error e => rfl
  simp only [SoundNorm, Sound, h]

/-! ## Counterexamples as theorems -/

/-- Lists of values the guards let through (decidable form of `AccList`). -/
def accListB (ok : Val → Bool) (ne : Bool) : Val → Bool
  | .inil => !ne
  | .icons x rest => ok x && accListB ok false rest
  | _ => false

/-- Values the guards let through (decidable form of `AccV` for `guardSem`). -/
def accB (F : Format) : Tmpl Hole → Val → Bool
  | .nil, .nil => true
  | .lit _ k, v => accB F k v
  | .hole h k, .str x v => ((h.guard.branchFor x).isSome && x.all F.C.valid) && accB F k v
  | .rep _ ne _ body k, .rep items v => accListB (accB F body) ne items && accB F k v
  | _, _ => false

theorem accListB_sound {ok : Val → Bool} {p : Val → Prop} (hp : ∀ x, ok x = true → p x) :
    ∀ (ne : Bool) (v : Val), accListB ok ne v = true → AccList p ne v := by
  intro ne v
  induction v generalizing ne with
  | inil => intro h; simpa [accListB, AccList] using h
  | icons x r _ ihr =>
    intro h
    simp only [accListB, Bool.and_eq_true] at h
    exact ⟨hp x h.1, ihr false h.2⟩
  | _ => intro h; simp [accListB] at h

theorem accB_sound (F : Format) :
    ∀ (t : Tmpl Hole) (v : Val), accB F t v = true → AccV (guardSem F).acc t v := by
  intro t
  induction t with
  | nil => intro v h; cases v <;> simp_all [accB, AccV]
  | lit cs k ih => intro v h; exact ih v h
  | hole hl k ih =>
    intro v h
    cases v with
    | str x v =>
      simp only [accB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hb, hv⟩, hk⟩ := h
      exact ⟨⟨hv, hb⟩, ih v hk⟩
    | _ => simp [accB] at h
  | rep j ne sep body k ihb ihk =>
    intro v h
    cases v with
    | rep items v =>
      simp only [accB, Bool.and_eq_true] at h
      exact ⟨accListB_sound (fun x hx => ihb x hx) ne items h.1, ihk v h.2⟩
    | _ => simp [accB] at h

/-- The kinds of the tokens of a lexing; `none` for a lexer error. -/
def shapesOf {F : Format} : Except F.L.Err (List F.L.Tok) → Option (List String)
  | .ok ts => some (ts.map F.shape)
  | .error _ => none

/-- Whether two values refute (R): the guards let both through, they have the same form,
and their texts lex to tokens of other kinds, or one of them does not lex. -/
def refutes (v v' : Val) : Bool :=
  accB s.fmt s.tmpl v && accB s.fmt s.tmpl v' && v.like v' &&
    decide (shapesOf (s.lexOf v) ≠ shapesOf (s.lexOf v'))

/-- **A counterexample means that (R) fails.** No skeleton fits both values: a skeleton
gives values of the same form tokens of the same kinds (`fill_shapes`). `refutes` is a
closed boolean equation for concrete values, so the kernel checks it by evaluation:

    theorem homepage_insecure : ¬ homepage.Sound :=
      SiteSpec.not_sound_of_refutes _ v v' (by decide +kernel)

with the values `lake exe check --kernel` prints. Unlike the verdict, this does not
evaluate the counterexample search. -/
theorem not_sound_of_refutes (v v' : Val) (h : s.refutes v v' = true) : ¬ s.Sound := by
  rintro ⟨A, hA⟩
  simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hl⟩, hne⟩ := h
  rw [hA v (accB_sound _ _ _ h1), hA v' (accB_sound _ _ _ h2)] at hne
  exact hne (congrArg some (fill_shapes _ _ _ _ _ _ hl))

/-- Like `refutes`, for what the consumer's parser makes of the tokens. -/
def refutesNorm (v v' : Val) : Bool :=
  accB s.fmt s.tmpl v && accB s.fmt s.tmpl v' && v.like v' &&
    decide (shapesOf (s.parsed v) ≠ shapesOf (s.parsed v'))

/-- **A counterexample after `normalize` means that `SoundNorm` fails.** It says nothing
about (R): the tokens before `normalize` may follow a skeleton. -/
theorem not_soundNorm_of_refutes (v v' : Val) (h : s.refutesNorm v v' = true) :
    ¬ s.SoundNorm := by
  rintro ⟨A, hA⟩
  simp only [refutesNorm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hl⟩, hne⟩ := h
  rw [hA v (accB_sound _ _ _ h1), hA v' (accB_sound _ _ _ h2)] at hne
  exact hne (congrArg some (fill_shapes _ _ _ _ _ _ hl))

/-- The inner site of the nested hole `i`, as `problem` checks it. -/
def innerAt? (i : Nat) : Option SiteSpec :=
  (s.nests.find? (·.hole == i)).bind fun n =>
    ((s.guards[n.hole]?).bind Guard.codec?).map (s.innerSite n)

/-- The inner site along a path of nested holes, outermost first. -/
def innerPath? : SiteSpec → List Nat → Option SiteSpec
  | s, [] => some s
  | s, i :: p => (s.innerAt? i).bind fun t => innerPath? t p

/-- Whether two values refute (R) for the inner site along `p`. -/
def refutesAt (p : List Nat) (v v' : Val) : Bool :=
  match s.innerPath? p with
  | some t => t.refutes v v'
  | none => false

/-- **An inner counterexample means that (R) fails for the inner site**: the inner
consumer reads the inner text, as the outer layer gives it back, with tokens that depend
on the values. -/
theorem not_sound_at (p : List Nat) (v v' : Val) (h : s.refutesAt p v v' = true) :
    ∃ t, s.innerPath? p = some t ∧ ¬ t.Sound := by
  unfold refutesAt at h
  split at h
  · rename_i t ht
    exact ⟨t, ht, t.not_sound_of_refutes v v' h⟩
  · contradiction

/-- Like `refutesAt`, for what the inner consumer's parser makes of the tokens. -/
def refutesNormAt (p : List Nat) (v v' : Val) : Bool :=
  match s.innerPath? p with
  | some t => t.refutesNorm v v'
  | none => false

theorem not_soundNorm_at (p : List Nat) (v v' : Val) (h : s.refutesNormAt p v v' = true) :
    ∃ t, s.innerPath? p = some t ∧ ¬ t.SoundNorm := by
  unfold refutesNormAt at h
  split at h
  · rename_i t ht
    exact ⟨t, ht, t.not_soundNorm_of_refutes v v' h⟩
  · contradiction

/-- The evidence for a counterexample verdict: the path of nested holes to the site
with the counterexample (empty for the site itself), the harmless values and the values
with the attack. -/
def refutation : Nat → SiteSpec → Option (List Nat × Val × Val)
  | 0, _ => none
  | n + 1, s =>
    match s.verdict with
    | .counterexample cx => some ([], cx.base, cx.attack)
    | .innerCounterexample i _ =>
      (s.innerAt? i).bind fun t => (refutation n t).map fun (p, v, v') => (i :: p, v, v')
    | _ => none

/-- **A kernel-checked verdict.** `s.verdict.isProved = true` is a closed boolean
equation, so the kernel can check it by evaluation:

    theorem findCustomer_sound : findCustomer.Sound :=
      SiteSpec.sound_of_isProved _ (by decide +kernel)

The proof then rests on the kernel alone, not on the compiled `lake exe check`. -/
theorem sound_of_isProved (h : s.verdict.isProved = true) : s.Sound := by
  obtain ⟨A, hA⟩ := Verdict.exists_of_isProved h
  exact ⟨A, fun _ hv => s.verdict_sound hA hv⟩

/-- **(R) for the inner site of a nested token.** If the inner site, seen through the
codec `k` of the outer guard, is proved, then for all inner values the guards let
through, the text the program writes, as the outer layer reads it back, lexes to the
inner skeleton filled with the values. -/
theorem through_sound {k : Codec} (hk : s.through = some k) {A : Analysis s.fmt Hole}
    (h : s.verdict = .proved A) {v : Val} (hv : AccV (guardSem s.fmt).acc s.plainTmpl v) :
    lexList s.fmt.L (k.decodeAs (s.plainText v)) = .ok (A.expected (guardSem s.fmt).read v) := by
  have ht : s.tmpl = s.plainTmpl.through k := by simp [tmpl, hk]
  have hacc : s.Accepted v := by
    unfold Accepted
    rw [ht]
    exact accV_through s.fmt k _ v hv
  have := s.verdict_sound h hacc
  unfold lexOf render at this
  rw [ht, render_through s.fmt k _ v hv] at this
  exact this

/-- **Nesting.** The outer site's token holds what the outer guard `g` reads back for the
inner text (`verdict_sound` of the outer site). If all branches of `g` share the codec
`k`, that is the inner text read back by `k`, and the inner consumer lexes it as the
inner site's skeleton (`through_sound`). -/
theorem nest_sound {g : Guard} {k : Codec} (hg : g.codec? = some k) (hk : s.through = some k)
    {A : Analysis s.fmt Hole} (h : s.verdict = .proved A) {v : Val}
    (hv : AccV (guardSem s.fmt).acc s.plainTmpl v) (hacc : (g.branchFor (s.plainText v)).isSome) :
    lexList s.fmt.L (g.read (s.plainText v)) = .ok (A.expected (guardSem s.fmt).read v) := by
  rw [Guard.read_of_codec hg hacc]
  exact s.through_sound hk h hv

/-- **A nested site written as it is.** The outer hole of `Part.nest fmt body .raw` lets
through every text `body` writes for values its guards let through (the hypothesis
`hacc` of `nest_sound`): its guard (`nestGuard`) matches the texts of `body`'s template. -/
theorem nest_raw_accepted {F : Format} {body : List Part} {v : Val}
    (hv : AccV (guardSem F).acc (Parts.toTmpl body 0 .nil).1 v) :
    ((nestGuard .raw (Parts.toTmpl body 0 .nil).1).branchFor
      (Fmt.render (guardSem F).enc (Parts.toTmpl body 0 .nil).1 v)).isSome := by
  have h := Tmpl.textRegex_accepts (out := fun h : Hole => h.guard.outRegex)
    (enc := (guardSem F).enc) (acc := (guardSem F).acc)
    (fun h x hx => h.guard.outRegex_accepts hx.2) _ v hv
  simp only [nestGuard, Guard.regex, Guard.branchFor, Guard.bs, Guard.norm]
  simp [h]

end SiteSpec

end Nonject.Fmt
