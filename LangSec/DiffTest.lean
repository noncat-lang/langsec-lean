import LangSec.Spec
import LangSec.Core.Spec

/-!
# Differential test: inputs and the model side

The Lean model of a program is only as good as its translation. The
differential test runs the real encoder or validator of a hole and the Lean
model on the same inputs and compares the results (`docs/design.md`, §5).

This module holds the pure parts: a small deterministic random generator, the
input generator, and the model's answer for a hole. The process handling is in
`LangSec/Check/DiffTest.lean`.

Inputs are biased towards characters that matter for SQL injection, and include
non-ASCII text, characters outside the Basic Multilingual Plane (which UTF-16
languages store as two code units), and non-ASCII digits (which some languages
count as digits). Lone surrogates are not generated: Lean's `Char` cannot hold
them (`docs/design.md`, §6).
-/

namespace LangSec.DiffTest

open LangSec.Sql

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

/-- What the model says for one input: the encoded text, or whether the value is accepted. -/
inductive Answer where
  | output (s : List Char)
  | accept (b : Bool)
  deriving DecidableEq, Repr

/-- The model's answer for an input to a hole with guard `g`. -/
def modelAnswer {d : Dialect} (g : HoleGuard d) (v : List Char) : Answer :=
  match g.toGuard with
  | .str _ enc => .output (enc v)
  | .num accept => .accept (accept v)

/-- The model's answer for an input to a hole of a generic site (shell, HTML). -/
def coreModelAnswer {G : LangSec.Core.Lang} (g : LangSec.Core.Guard G) (v : List Char) : Answer :=
  match g with
  | .charset allowed => .accept (!v.isEmpty && v.all (· ∈ allowed))
  | .validator _ accept _ => .accept (accept v)
  | g => .output (g.encode v)

end LangSec.DiffTest
