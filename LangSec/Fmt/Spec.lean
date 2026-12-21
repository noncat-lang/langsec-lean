import LangSec.Fmt.Template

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

namespace LangSec.Fmt

open LangSec.Core Lexer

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
  the token's content is read by `fmt`. -/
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
  | .nest _ _ g, n, k => (.hole ⟨n, g, .nest⟩ k, n + 1)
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
  ((sampleCands F).find? fun v => (g.branchFor v).isSome && v.all F.C.valid).getD F.sample.toList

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

/-- Whether the token each hole's value ends up in has no constant content. -/
def Skel.firstCloseBare {F : Format} : Skel F Hole → Option Bool
  | .ret => none
  | .toks _ k => Skel.firstCloseBare k
  | .close _ _ pr po _ => some (pr.isEmpty && po.isEmpty)
  | .take _ _ => none
  | .rep _ b0 _ _ kE _ => Skel.firstCloseBare b0 <|> Skel.firstCloseBare kE
  | .fin (.close _ _ pr po) => some (pr.isEmpty && po.isEmpty)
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
  | some (bt, at') =>
    let free := diffPositions bt at'
    let found := (attackValues F []).filterMap fun a =>
      if !a.all F.C.valid then none else
      let v := valsFor (fun h => if h.idx = i then a else sampleFor F h.guard) n s.tmpl
      -- Only values the program lets through.
      if !(guardAccepts s.tmpl v) then none else
      let out := s.parsed v
      if sameStructure bt free out then none
      else some { hole := i, value := a, text := s.render v, outcome := out, intended := bt }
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
  bases (n : Nat) : Option (List s.fmt.L.Tok × List s.fmt.L.Tok) :=
    let F := s.fmt
    let cands (h : Hole) : List (List Char) :=
      ((sampleCands F).filter fun v => (h.guard.branchFor v).isSome && v.all F.C.valid).eraseDups
    -- The first set takes candidate `k1` of each hole; the second takes `k2`, and for
    -- every hole with two candidates or more a different one than the first set: the
    -- positions where the two token lists differ are the holes' own.
    let pick (k : Nat) (h : Hole) : List Char :=
      let cs := cands h
      if cs.isEmpty then sampleFor F h.guard else cs.getD (k % cs.length) []
    let pick2 (k1 k2 : Nat) (h : Hole) : List Char :=
      let cs := cands h
      if cs.isEmpty then sampleFor F h.guard else
      let i := if k2 % cs.length = k1 % cs.length then (k1 + 1) % cs.length else k2 % cs.length
      cs.getD i []
    let ks := List.range (sampleCands F).length
    (ks.flatMap fun k1 => (ks.filter (· != k1)).map fun k2 => (k1, k2)).findSome? fun (k1, k2) =>
      match s.parsed (valsFor (fun h => pick k1 h) n s.tmpl),
          s.parsed (valsFor (fun h => pick2 k1 k2 h) n s.tmpl) with
      | .ok bt, .ok at' => some (bt, at')
      | _, _ => none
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
        s!"hole {n.hole}: the guard's branches read the text back differently; a nested site needs one codec for all branches")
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

end SiteSpec

end LangSec.Fmt
