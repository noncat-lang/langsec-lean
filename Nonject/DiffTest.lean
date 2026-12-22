import Nonject.Fmt.Spec

/-!
# Differential test: inputs and the model side

The Lean model of a program is only as good as its translation. The
differential test runs the real encoder or validator of a hole and the Lean
model on the same inputs and compares the results (`docs/design.md`, §5).

This module holds the pure parts: a small deterministic random generator, the
input generators for one hole and for a whole site, and the text a site writes for its
inputs. The process handling is in `Nonject/Check/DiffTest.lean`.

Inputs are biased towards characters that matter for injection (SQL, shell, HTML), and include
non-ASCII text, characters outside the Basic Multilingual Plane (which UTF-16
languages store as two code units), and non-ASCII digits (which some languages
count as digits). Lone surrogates are not generated: Lean's `Char` cannot hold
them (`docs/design.md`, §6).
-/

namespace Nonject.DiffTest

/-- A splitmix64 random generator. Deterministic, so a run can be repeated with its seed. -/
structure Rng where
  state : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A number in `[0, n)`, for `n > 0`. -/
def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (x.toNat % n, r)

/-- An element of a non-empty list. -/
def Rng.pick (r : Rng) (xs : List α) [Inhabited α] : α × Rng :=
  let (i, r) := r.below xs.length
  (xs[i]!, r)

/-- Characters that are special in SQL string literals, comments or numbers. -/
def specialChars : List Char :=
  ['\'', '"', '\\', '`', '\x00', '\n', '\r', '\t', '\x1a', '\x08', '%', '_', '-', '#', '/',
   '*', ';', ' ', '$', '?', '.', 'e', 'E', '+']

def asciiAlnum : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789".toList

def asciiDigits : List Char := "0123456789".toList

/-- Non-ASCII characters: letters, a line separator, characters outside the BMP, and
digits of other scripts. -/
def nonAscii : List Char :=
  ['é', 'ü', 'ß', 'Ω', '日', '\u2028', '\u00a0', '😀', '𝟙', '١', '٣', '²', '①', '\uFEFF']

def asciiPunct : List Char := "!&()+,:<=>@[]^{|}~".toList

/-- One random character, biased towards the interesting ones. -/
def genChar (r : Rng) : Char × Rng :=
  let (k, r) := r.below 100
  if k < 35 then r.pick specialChars
  else if k < 60 then r.pick asciiAlnum
  else if k < 75 then r.pick asciiDigits
  else if k < 90 then r.pick nonAscii
  else r.pick asciiPunct

/-- A random input: short, mostly. Every fourth input is digits only, so that validators
also see inputs they should accept. -/
def genInput (r : Rng) : List Char × Rng := Id.run do
  let (k, r) := r.below 4
  let (len, r) := r.below 13
  let mut r := r
  let mut out := []
  for _ in [0:len] do
    let (c, r') := if k == 0 then r.pick asciiDigits else genChar r
    r := r'
    out := c :: out
  return (out, r)

/-- Inputs every run starts with: each interesting character alone, and typical attacks. -/
def seedInputs : List (List Char) :=
  [[]] ++ (specialChars ++ nonAscii).map ([·]) ++
  ["x' OR 1=1 -- ", "x\\' OR 1=1 -- ", "1 OR 1=1", "1;DROP TABLE users", "''", "\\\\'",
   "0", "42", "007", "-5", "1.5", "1e5", " 1", "1 ", "1\n", "١٢٣"].map String.toList

/-- `count` inputs: the seeds, then random ones. -/
def inputs (seed : UInt64) (count : Nat) : List (List Char) := Id.run do
  let mut r : Rng := ⟨seed⟩
  let mut out := seedInputs.reverse
  for _ in [seedInputs.length:count] do
    let (v, r') := genInput r
    r := r'
    out := v :: out
  return (out.reverse.take (max count seedInputs.length))

/-- What the model says for one input: the encoded text (or the text of the whole site),
or whether the value is accepted. -/
inductive Answer where
  | output (s : List Char)
  | accept (b : Bool)
  deriving DecidableEq, Repr

/-- The model lets the value through and the code rejects it. The theorem then covers more
values than the code writes, which is harmless; every other difference is not. -/
def Answer.onlyModel (model real : Answer) : Bool :=
  real == .accept false && model != .accept false

/-! ## Pairs of characters -/

/-- The characters a guard treats specially: line breaks, the characters its codecs
rewrites or replaces, then those its conditions mention. -/
def pairChars (g : Fmt.Guard) : List Char :=
  (['\r', '\n'] ++ g.rules.flatMap (·.1) ++ g.bs.flatMap (·.codec.keys) ++ g.bs.flatMap (·.cond.mentioned)).eraseDups

/-- Inputs for code that looks at two neighbouring characters (`\r\n` as one line break),
which a model that writes one character at a time does not describe. Random characters
rarely give a certain pair. Every ordered pair of the first 16 characters of `cs`, between
two letters, then 200 random pairs of all of them, inside random text. -/
def pairInputs (cs : List Char) (seed : UInt64) : List (List Char) := Id.run do
  let first := cs.take 16
  let mut out := (first.flatMap fun x => first.map fun y => ['a', x, y, 'b']).reverse
  let mut r : Rng := ⟨seed⟩
  for _ in [0:200] do
    let (x, r1) := r.pick cs
    let (y, r2) := r1.pick cs
    let (t, r3) := genInput r2
    let (k, r4) := r3.below (t.length + 1)
    r := r4
    out := (t.take k ++ [x, y] ++ t.drop k) :: out
  return out.reverse

/-- The texts a guard rewrites, alone, between letters, and twice in a row. -/
def ruleInputs (g : Fmt.Guard) : List (List Char) :=
  g.rules.flatMap fun (a, _) => [a, ['a'] ++ a ++ ['b'], a ++ a]

/-- The inputs for one hole: `inputs`, then pairs of the characters its guard treats
specially and the texts it rewrites. -/
def guardInputs (g : Fmt.Guard) (seed : UInt64) (count : Nat) : List (List Char) :=
  inputs seed count ++ pairInputs (pairChars g) seed ++ ruleInputs g

/-! ## Whole sites -/

section Site

open Fmt

/-- A hole of a whole site: its guard, and a harmless value the guard lets through. -/
structure SiteHole where
  guard : Guard
  sample : List Char

mutual
/-- The holes that take a value of the program, from left to right: a nested site counts
with its own holes. None if there is a repetition (not supported). -/
def siteHoles (F : Format) : List Part → Option (List SiteHole)
  | [] => some []
  | p :: ps => return (← partHoles F p) ++ (← siteHoles F ps)

def partHoles (F : Format) : Part → Option (List SiteHole)
  | .lit _ => some []
  | .hole g | .opaque g _ => some [⟨g, SiteSpec.sampleFor F g⟩]
  | .join .. | .terminated .. => none
  | .nest fmt body _ => siteHoles fmt body
end

mutual
/-- The text the parts write for the values of `siteHoles`, and the values left over. No
text if a guard rejects its value (or there is a repetition). -/
def writeParts : List Part → List (List Char) → Option (List Char) × List (List Char)
  | [], vs => (some [], vs)
  | p :: ps, vs =>
    let (a, vs) := writePart p vs
    let (b, vs) := writeParts ps vs
    (return (← a) ++ (← b), vs)

def writePart : Part → List (List Char) → Option (List Char) × List (List Char)
  | .lit s, vs => (some s.toList, vs)
  | .hole g, vs | .opaque g _, vs => (vs.head?.bind (through g), vs.tail)
  | .nest _ body g, vs =>
    let (t, vs) := writeParts body vs
    (t.bind (through g), vs)
  | .join .., vs | .terminated .., vs => (none, vs)
where
  through (g : Guard) (v : List Char) : Option (List Char) :=
    if (g.branchFor v).isSome then some (g.encode v) else none
end

/-- The model's answer for a whole site: its text, or a rejection. -/
def siteAnswer (parts : List Part) (vs : List (List Char)) : Answer :=
  match (writeParts parts vs).1 with
  | some t => .output t
  | none => .accept false

/-- Inputs for a whole site: harmless values; the inputs of each hole with harmless values
in the others (`count` in total, and the pairs of each hole); and with several holes
`count` random ones for all of them at once, fitted to the guards where possible. -/
def siteInputs (hs : List SiteHole) (seed : UInt64) (count : Nat) : List (List (List Char)) :=
  Id.run do
  let samples := hs.map (·.sample)
  let mut out := [[samples]]
  for (h, i) in hs.zipIdx do
    out := (guardInputs h.guard (seed + i.toUInt64) (count / hs.length)).map (samples.set i) :: out
  if hs.length > 1 then
    let mut r : Rng := ⟨seed + hs.length.toUInt64⟩
    let mut all := []
    for _ in [0:count] do
      let mut vs := []
      for h in hs do
        let (v, r') := genInput r
        r := r'
        vs := h.guard.fitValue v :: vs
      all := vs.reverse :: all
    out := all :: out
  return out.reverse.flatten

end Site

end Nonject.DiffTest
