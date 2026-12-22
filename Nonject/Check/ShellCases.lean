import Lean
import Nonject

/-!
# `lake exe shell-cases`

```
lake exe shell-cases [--count N] [--seed S]
```

Writes test cases for comparing the shell block (`Nonject/Fmt/Blocks/Shell.lean`) with real shells, one JSON
object per line: `{"text": "printargs ...", "expect": ["arg1", ...]}`.
`scripts/test-shells.py` runs each text with `sh -c` (after defining
`printargs` to print its arguments) and checks that the shell's argv is exactly
the model's words.

The texts are `printargs` followed by random text, and by values written with the
encoders the package proves safe (`shlexQuote`, `sqEscape`, `dqEscape`). A case
is written only if the model lexes the text to words alone; otherwise its
`expect` is `"reject"` and the case is only counted (the model fails closed).
-/

namespace Nonject.Check.ShellCases

open Lean Nonject Nonject.Shell Nonject.DiffTest Nonject.Fmt.Desc

def mkCase (text : List Char) : Json :=
  let e : Json :=
    match Core.Lexer.lexList Fmt.Blocks.Sh.command.lexer text with
    | .ok (⟨"word", w⟩ :: rest) =>
      if w = "printargs".toList then
        match rest.mapM (fun t => if t.kind == "word" then some (Json.str (String.ofList t.text)) else none) with
        | some args => Json.arr args.toArray
        | none => Json.str "reject"
      else Json.str "reject"
    | _ => Json.str "reject"
  Json.mkObj [("text", Json.str (String.ofList text)), ("expect", e)]

def cases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let random := inputs seed count
  let pre := "printargs ".toList
  let mut out : Array Json := #[]
  for v in random do
    out := out.push (mkCase (pre ++ v))
  let mut r : Rng := ⟨seed + 7⟩
  for v in random do
    let (w, r') := genInput r
    r := r'
    out := out.push (mkCase (pre ++ v ++ " ".toList ++ w))
  for v in seedInputs ++ random do
    if v.all (· != '\x00') then
      out := out.push (mkCase (pre ++ shlexQuote v))
      out := out.push (mkCase (pre ++ "x=".toList ++ shlexQuote v ++ " y".toList))
      out := out.push (mkCase (pre ++ ['\''] ++ sqEscape.encode v ++ "' z".toList))
      out := out.push (mkCase (pre ++ ['"'] ++ dqEscape.encode v ++ "\"".toList))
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
  match parseArgs args (2000, 1) with
  | .error e =>
    IO.eprintln s!"shell-cases: {e}\nusage: lake exe shell-cases [--count N] [--seed S]"
    return 2
  | .ok (count, seed) =>
    let stdout ← IO.getStdout
    for c in cases seed count do
      stdout.putStrLn c.compress
    return 0

end Nonject.Check.ShellCases

def main (args : List String) : IO UInt32 := Nonject.Check.ShellCases.run args
