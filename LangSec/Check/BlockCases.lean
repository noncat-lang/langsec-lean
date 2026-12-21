import Lean
import LangSec

/-!
# `lake exe block-cases`

```
lake exe block-cases [--count N] [--seed S]
```

Writes test cases for comparing the building blocks (`LangSec/Fmt/Blocks.lean`) with
the real functions, one JSON object per line:

* `{"block": id, "text": t, "expect": [[kind, content], ...]}`: the block's tokens
  for `t`, after the block's `normalize`; `"expect": "reject"` if the block rejects
  `t` (such cases are only counted: the model fails closed);
* `{"encoder": id, "value": v, "expect": e}`: the text the guard writes for `v`.

`scripts/test-blocks.py` runs each case against the real function (Python, Java,
`wc -l`, `ls -b`). The texts are every string up to length 4 over a small alphabet of
the block's special characters, and random strings.
-/

namespace LangSec.Check.BlockCases

open Lean LangSec LangSec.Fmt LangSec.Fmt.Blocks LangSec.Fmt.Desc LangSec.DiffTest

/-- The blocks under test, with their alphabets. -/
def blocks : List (String × Desc × List Char) :=
  [("coreutils.lines", Coreutils.lines, ['\n', 'a', '\r']),
   ("coreutils.nul", Coreutils.nulRecords, ['\x00', 'a', '\n']),
   ("py.split,", Py.split ',', [',', 'a', ' ']),
   ("py.split", Py.splitWs, [' ', 'a', '\t', '\u3000', '\x1c', '\x85']),
   ("py.splitlines", Py.splitlines, ['\n', '\r', 'a', '\x0b', '\u2028', '\x1f']),
   ("py.csv", Py.csvReader, [',', '"', '\n', '\r', 'a']),
   ("java.split,", Java.split ',', [',', 'a', ' '])]

/-- Every string over `cs` up to length `n`. -/
def allStrings (cs : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [[]] ++ (allStrings cs n).flatMap fun s => cs.map (· :: s)

def blockCase (id : String) (D : Desc) (t : List Char) : Json :=
  let e : Json :=
    match Core.Lexer.lexList D.lexer t with
    | .ok ts => Json.arr ((D.normalize ts).map fun tk =>
        Json.arr #[Json.str tk.kind, Json.str (String.ofList tk.text)]).toArray
    | .error _ => Json.str "reject"
  Json.mkObj [("block", Json.str id), ("text", Json.str (String.ofList t)), ("expect", e)]

/-- The guards under test. -/
def encoders : List (String × Fmt.Guard) :=
  [("py.csvfield", Py.csvField), ("py.csvonlyfield", Py.csvOnlyField),
   ("py.shlex", Py.shlexQuote), ("coreutils.ls-b", Coreutils.lsB)]

def encCase (id : String) (g : Fmt.Guard) (v : List Char) : Option Json :=
  if (g.branchFor v).isSome then
    some (Json.mkObj [("encoder", Json.str id), ("value", Json.str (String.ofList v)),
      ("expect", Json.str (String.ofList (g.encode v)))])
  else none

def cases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let mut out : Array Json := #[]
  let mut r : Rng := ⟨seed⟩
  for (id, D, alpha) in blocks do
    for t in (allStrings alpha 4).eraseDups do
      out := out.push (blockCase id D t)
    for _ in [0:count] do
      let (t, r') := genInput r
      r := r'
      -- Mix in the block's own special characters.
      let (k, r'') := r.below (t.length + 1)
      r := r''
      let (c, r''') := r.pick alpha
      r := r'''
      out := out.push (blockCase id D (t.take k ++ [c] ++ t.drop k))
  let values := seedInputs ++ inputs (seed + 3) count ++
    ["a,b", "a\"b", "a\r\nb", "", " ", "a b", "a\\b", "-x", "\x01\x7f"].map String.toList
  for (id, g) in encoders do
    for v in values do
      if v.all (· != '\x00') then
        if let some j := encCase id g v then out := out.push j
  return out.toList

def parseArgs : List String → Nat × UInt64 → Except String (Nat × UInt64)
  | [], o => .ok o
  | "--count" :: n :: rest, (_, s) =>
    match n.toNat? with
    | some k => parseArgs rest (k, s)
    | none => .error s!"--count: not a number: {n}"
  | "--seed" :: n :: rest, (c, _) =>
    match n.toNat? with
    | some k => parseArgs rest (c, k.toUInt64)
    | none => .error s!"--seed: not a number: {n}"
  | a :: _, _ => .error s!"unknown argument: {a}"

def run (args : List String) : IO UInt32 := do
  match parseArgs args (500, 1) with
  | .error e =>
    IO.eprintln s!"block-cases: {e}\nusage: lake exe block-cases [--count N] [--seed S]"
    return 2
  | .ok (count, seed) =>
    let stdout ← IO.getStdout
    for c in cases seed count do
      stdout.putStrLn c.compress
    return 0

end LangSec.Check.BlockCases

def main (args : List String) : IO UInt32 := LangSec.Check.BlockCases.run args
