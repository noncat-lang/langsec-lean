import Lean
import LangSec
import LangSec.Check.Eval

/-!
# `lake exe difftest`

```
lake exe difftest [--count N] [--seed S] [--max-mismatches K] Module Decl Hole -- Command...
```

Compares the real encoder or validator of one hole with its Lean model.

* `Module`, `Decl`: the built module and the `LangSec.SiteSpec` declaration in it;
* `Hole`: the hole number (from 0); its guard is the model;
* `Command...`: starts the adapter, a small program in the target language that
  calls the real function.

## Adapter protocol

The adapter reads one JSON object per line from stdin and answers each with one
JSON object per line on stdout, in order, flushing after each line:

* request: `{"input": "<value>"}`
* answer of an encoder: `{"output": "<encoded value>"}`
* answer of a validator: `{"accept": true}` or `{"accept": false}`. A validator
  that rejects by throwing should be answered with `{"accept": false}`.

Exit code: 0 if every answer matches the model, 1 on a mismatch, 2 on a usage
or protocol error.
-/

namespace LangSec.Check.DiffTest

open Lean LangSec LangSec.Sql LangSec.DiffTest

def str (cs : List Char) : String := String.ofList cs

def answerText : Answer → String
  | .output s => s!"output {repr (str s)}"
  | .accept b => s!"accept {b}"

/-- Parse the adapter's answer line. -/
def parseAnswer (line : String) : Except String Answer := do
  let j ← Json.parse line
  match j.getObjValAs? String "output" with
  | .ok s => return .output s.toList
  | .error _ =>
    match j.getObjValAs? Bool "accept" with
    | .ok b => return .accept b
    | .error _ => throw s!"expected {"{"}\"output\": ...{"}"} or {"{"}\"accept\": ...{"}"}, got: {line}"

structure Options where
  count : Nat := 1000
  seed : UInt64 := 1
  maxMismatches : Nat := 10
  module : Name := .anonymous
  decl : Name := .anonymous
  hole : Nat := 0
  command : List String := []

def usage : String :=
  "usage: lake exe difftest [--count N] [--seed S] [--max-mismatches K] Module Decl Hole -- Command..."

def parseArgs : List String → Options → Except String Options
  | "--count" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--count: not a number: {n}"
    parseArgs rest { o with count := n }
  | "--seed" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--seed: not a number: {n}"
    parseArgs rest { o with seed := n.toUInt64 }
  | "--max-mismatches" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--max-mismatches: not a number: {n}"
    parseArgs rest { o with maxMismatches := n }
  | m :: d :: h :: "--" :: cmd, o => do
    let some h := h.toNat? | throw s!"hole: not a number: {h}"
    if cmd.isEmpty then throw "missing adapter command after --"
    return { o with module := m.toName, decl := d.toName, hole := h, command := cmd }
  | _, _ => throw usage

def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := o.module }] {}
  let some info := env.find? o.decl
    | IO.eprintln s!"difftest: {o.decl} not found in {o.module}"; return 2
  -- The site's name and the model of the hole, for each kind of site specification.
  let site : Except String (String × Option (List Char → Answer)) :=
    if info.type == mkConst ``SiteSpec then
      (evalSpec env o.decl).map fun spec =>
        (spec.name, spec.holes[o.hole]?.map fun (g, _) => modelAnswer g)
    else if info.type == mkConst ``Shell.SiteSpec then
      (evalAs (Core.Spec Shell.lang) env o.decl).map fun spec =>
        (spec.name, spec.holes[o.hole]?.map fun (g, _) => coreModelAnswer g)
    else if info.type == mkConst ``Html.SiteSpec then
      (evalAs (Core.Spec Html.lang) env o.decl).map fun spec =>
        (spec.name, spec.holes[o.hole]?.map fun (g, _) => coreModelAnswer g)
    else .error "not a site specification"
  let (name, model) ← match site with
    | .ok r => pure r
    | .error e => IO.eprintln s!"difftest: cannot evaluate {o.decl}: {e}"; return 2
  let some model := model
    | IO.eprintln s!"difftest: {name} has no hole {o.hole}"; return 2
  let some cmd := o.command.head? | return 2
  let child ← IO.Process.spawn
    { cmd, args := o.command.tail.toArray, stdin := .piped, stdout := .piped, stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let mut mismatches := 0
  let mut tested := 0
  for v in inputs o.seed o.count do
    stdin.putStrLn (Json.mkObj [("input", Json.str (str v))]).compress
    stdin.flush
    let line ← child.stdout.getLine
    if line.isEmpty then
      IO.eprintln s!"difftest: the adapter closed its output after {tested} inputs"
      return 2
    let real ← match parseAnswer line with
      | .ok a => pure a
      | .error e => IO.eprintln s!"difftest: {e}"; return 2
    tested := tested + 1
    let model := model v
    if real != model then
      mismatches := mismatches + 1
      IO.println s!"MISMATCH  input {repr (str v)}"
      IO.println s!"    model: {answerText model}"
      IO.println s!"    real:  {answerText real}"
      if mismatches ≥ o.maxMismatches then break
  stdin.flush
  IO.println s!"difftest: {name}, hole {o.hole}: {tested} inputs, {mismatches} mismatches (seed {o.seed})"
  return if mismatches == 0 then 0 else 1

end LangSec.Check.DiffTest

def main (args : List String) : IO UInt32 := LangSec.Check.DiffTest.run args
