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

instance : Coe String Part := ⟨.lit⟩

/-- A hole: its guard, and its number in the order of the template (from 0). -/
structure Hole where
  idx : Nat
  guard : Guard
  deriving Repr

mutual
def Part.toTmpl : Part → Nat → Tmpl Hole → Tmpl Hole × Nat
  | .lit s, n, k => (.lit s.toList k, n)
  | .hole g, n, k => (.hole ⟨n, g⟩ k, n + 1)
  | .join sep body ne, n, k =>
    let (b, n') := Parts.toTmpl body n .nil
    (.rep true ne sep.toList b k, n')
  | .terminated sep body, n, k =>
    let (b, n') := Parts.toTmpl body n .nil
    (.rep false false sep.toList b k, n')

def Parts.toTmpl : List Part → Nat → Tmpl Hole → Tmpl Hole × Nat
  | [], n, k => (k, n)
  | p :: ps, n, k =>
    -- The holes are numbered from left to right: number `p` first.
    let (_, n1) := p.toTmpl n .nil
    let (rest, n2) := Parts.toTmpl ps n1 k
    let (t, _) := p.toTmpl n rest
    (t, n2)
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

/-- The guards as the analysis sees them. -/
def guardSem (F : Format) : HoleSem F Hole where
  enc h := h.guard.encode
  read h := h.guard.read
  acc h := h.guard.Accepts F.C
  ends h s0 := (h.guard.endsAt F.C s0).map List.eraseDups
  ok {h s0 E} hE v hv T f a := by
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

namespace SiteSpec

variable (s : SiteSpec)

def tmpl : Tmpl Hole := (Parts.toTmpl s.parts 0 .nil).1

def holeCount : Nat := (Parts.toTmpl s.parts 0 .nil).2

/-- The holes' guards, by hole number. -/
def guards : List Guard := (holesOf s.tmpl).map (·.guard)

def render (v : Val) : List Char := Fmt.render (guardSem s.fmt).enc s.tmpl v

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

def describe : AErr s.fmt Hole → String
  | .lex e => s!"the constant text cannot be lexed: {s.fmt.errText e}"
  | .holeContext h msg => s!"hole {h.idx}: {msg}"
  | .notSafe h _ => s!"hole {h.idx}: the guard is not proved safe here"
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
  let base := valsFor (fun h => sampleFor F h.guard) n s.tmpl
  let alt := valsFor (fun h => sample2For F h.guard) n s.tmpl
  match s.parsed base, s.parsed alt with
  | .ok bt, .ok at' =>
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
  | _, _ => none
where
  /-- Whether the guards let the values through (decidable form of `Accepted`). -/
  guardAccepts : Tmpl Hole → Val → Bool
    | .nil, .nil => true
    | .lit _ k, v => guardAccepts k v
    | .hole h k, .str x v => (h.guard.branchFor x).isSome && x.all s.fmt.C.valid && guardAccepts k v
    | .rep _ _ _ body k, .rep items v => itemsOk body items && guardAccepts k v
    | _, _ => false
  itemsOk (body : Tmpl Hole) : Val → Bool
    | .inil => true
    | .icons x rest => guardAccepts body x && itemsOk body rest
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

/-- The verdict on a site. -/
def verdict : Verdict s.fmt :=
  match s.contract with
  | .none why => .notProved s!"no contract: {why}"
  | _ =>
    match analyze (guardSem s.fmt) s.tmpl with
    | .ok A =>
      match s.ambiguousRep A with
      | some r => .notProved s!"repetition {r}: the number of items is not visible in the tokens (an empty list may read like a list of one empty item); declare the list non-empty or reject empty items"
      | none => .proved A
    | .error e =>
      match s.search with
      | some cx => .counterexample cx
      | none => .notProved (s.describe e)

/-- **A `proved` verdict means (R)**: for all values the guards let through, the text
lexes to the skeleton filled with the values (as read back). -/
theorem verdict_sound {A : Analysis s.fmt Hole} (h : s.verdict = .proved A) {v : Val}
    (hv : s.Accepted v) : s.lexOf v = .ok (A.expected (guardSem s.fmt).read v) := by
  unfold verdict at h
  split at h
  · contradiction
  · split at h
    · rename_i A' hA
      split at h
      · contradiction
      · simp only [Verdict.proved.injEq] at h
        subst h
        exact analyze_sound (guardSem s.fmt) hA hv
    · split at h <;> contradiction

end SiteSpec

end LangSec.Fmt
