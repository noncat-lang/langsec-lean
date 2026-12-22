import Nonject.Fmt.Desc
import Nonject.DiffTest

/-!
# Comparing a building block with a reference oracle

The version 1 models of SQL, the shell and HTML are reference oracles: each building
block that replaces one is run on many texts next to it, and the two must agree. The
texts are the block's probe texts (every transition from every reachable state), all
short strings over its special characters, and random texts.

Agreeing means: both reject the text, or both accept it with the same tokens (the
oracle's tokens are mapped to the block's). Every other outcome is a difference, and
a test fails unless the difference is one the block's documentation names (`allowed`).
-/

namespace NonjectTest.Reference

open Nonject Nonject.Fmt.Desc Nonject.DiffTest

/-- Texts to compare on. -/
def texts (D : Desc) (alpha : List Char) (n count : Nat) (seed : UInt64 := 1) :
    List (List Char) := Id.run do
  let probes := D.probeTexts
  let chars := (alpha ++ "aZ0 ".toList).eraseDups
  let short := (allStrings chars n)
  let mut rnd : List (List Char) := []
  let mut r : Rng := ⟨seed⟩
  for _ in [0:count] do
    let (p1, r1) := r.pick probes
    let (p2, r2) := r1.pick probes
    let (len, r3) := r2.below 10
    let mut t := []
    let mut r' := r3
    for _ in [0:len] do
      let (c, r'') := r'.pick chars
      r' := r''
      t := c :: t
    r := r'
    rnd := (p1 ++ t) :: (p1 ++ p2) :: rnd
  return dedup (probes ++ short ++ rnd.reverse)
where
  allStrings (cs : List Char) : Nat → List (List Char)
    | 0 => [[]]
    | n + 1 => [[]] ++ (allStrings cs n).flatMap fun s => cs.map (· :: s)

/-- What a lexer says about a text: the tokens, or the reason it rejects it. -/
abbrev Result := Except String (List Tok)

structure Diff where
  text : String
  block : String
  oracle : String
  deriving Repr

def showResult : Result → String
  | .ok ts => " ".intercalate (ts.map Desc.tokText)
  | .error e => s!"error: {e}"

def blockResult (D : Desc) (t : List Char) : Result :=
  match Core.Lexer.lexList D.lexer t with
  | .ok ts => .ok ts
  | .error e => .error (Desc.errText e)

/-- The differences between the block and the oracle that `allowed` does not explain. -/
def compare (D : Desc) (oracle : List Char → Result)
    (allowed : List Char → Result → Result → Bool) (ts : List (List Char)) : List Diff :=
  ts.filterMap fun t =>
    let b := blockResult D t
    let o := oracle t
    let same := match b, o with
      | .ok x, .ok y => x == y
      | .error _, .error _ => true
      | _, _ => false
    if same || allowed t b o then none
    else some ⟨String.ofList t, showResult b, showResult o⟩

/-- How many texts both accept (to see that the comparison is not vacuous). -/
def accepted (D : Desc) (oracle : List Char → Result) (ts : List (List Char)) : Nat :=
  (ts.filter fun t => (blockResult D t).toBool && (oracle t).toBool).length

end NonjectTest.Reference
