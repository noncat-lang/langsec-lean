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

## Consumers

```
lake exe difftest --consumer [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command...
```

Compares a consumer's real parser with its model, a `LangSec.Fmt.Desc.Desc`
declaration. The adapter calls the real parser and answers each request with the
tokens it found, in the model's terms:

* request: `{"text": "<text>"}`
* answer: `{"tokens": [["<kind>", "<content>"], ...]}`, or `{"reject": true}` if the
  parser rejects the text.

The texts take every transition of the model from every reachable state
(`Desc.probeTexts`), alone and two in a row; every string up to length 4 over the
model's special characters (at most 6 of them, and `a`); and random texts with those
characters mixed in. A text the
model rejects is not a mismatch (the model fails closed).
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
  consumer : Bool := false
  count : Nat := 1000
  seed : UInt64 := 1
  maxMismatches : Nat := 10
  module : Name := .anonymous
  decl : Name := .anonymous
  hole : Nat := 0
  command : List String := []

def usage : String :=
  "usage: lake exe difftest [--count N] [--seed S] [--max-mismatches K] Module Decl Hole -- Command...\n" ++
  "       lake exe difftest --consumer [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command..."

def parseArgs : List String → Options → Except String Options
  | "--consumer" :: rest, o => parseArgs rest { o with consumer := true }
  | "--count" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--count: not a number: {n}"
    parseArgs rest { o with count := n }
  | "--seed" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--seed: not a number: {n}"
    parseArgs rest { o with seed := n.toUInt64 }
  | "--max-mismatches" :: n :: rest, o => do
    let some n := n.toNat? | throw s!"--max-mismatches: not a number: {n}"
    parseArgs rest { o with maxMismatches := n }
  | m :: d :: "--" :: cmd, o => do
    if !o.consumer then throw usage
    if cmd.isEmpty then throw "missing adapter command after --"
    return { o with module := m.toName, decl := d.toName, command := cmd }
  | m :: d :: h :: "--" :: cmd, o => do
    let some h := h.toNat? | throw s!"hole: not a number: {h}"
    if cmd.isEmpty then throw "missing adapter command after --"
    return { o with module := m.toName, decl := d.toName, hole := h, command := cmd }
  | _, _ => throw usage

/-- The model's answer for a Fmt guard. -/
def fmtModelAnswer (g : Fmt.Guard) (v : List Char) : Answer :=
  let validator := g.bs.all fun b => b.pre.isEmpty && b.post.isEmpty && b.codec == .id
  if validator then .accept (g.branchFor v).isSome
  else match g.branchFor v with
    | some b => .output (b.encode v)
    | none => .accept false

/-- Every string over `cs` up to length `n`. -/
def allStrings (cs : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [[]] ++ (allStrings cs n).flatMap fun s => cs.map (· :: s)

def tokensJson (ts : List Fmt.Desc.Tok) : Json :=
  Json.arr (ts.map fun t => Json.arr #[Json.str t.kind, Json.str (str t.text)]).toArray

def runConsumer (o : Options) (env : Environment) : IO UInt32 := do
  let D ← match evalAs Fmt.Desc.Desc env o.decl with
    | .ok d => pure d
    | .error e => IO.eprintln s!"difftest: cannot evaluate {o.decl}: {e}"; return 2
  let alpha := D.specialChars.take 6 ++ ['a']
  let probes := D.probeTexts
  let mut texts := probes ++ (allStrings alpha 4).eraseDups
  let mut r : Rng := ⟨o.seed⟩
  for _ in [0:o.count] do
    -- Two probes in a row, and random text with special characters mixed in.
    let (p1, r1) := r.pick probes
    let (p2, r2) := r1.pick probes
    let (t, r3) := genInput r2
    let (k, r4) := r3.below (t.length + 1)
    let (c, r5) := r4.pick alpha
    r := r5
    texts := texts ++ [p1 ++ p2, t.take k ++ [c] ++ t.drop k]
  let some cmd := o.command.head? | return 2
  let child ← IO.Process.spawn
    { cmd, args := o.command.tail.toArray, stdin := .piped, stdout := .piped, stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let mut mismatches := 0
  let mut tested := 0
  let mut rejected := 0
  for t in texts do
    stdin.putStrLn (Json.mkObj [("text", Json.str (str t))]).compress
    stdin.flush
    let line ← child.stdout.getLine
    if line.isEmpty then
      IO.eprintln s!"difftest: the adapter closed its output after {tested} texts"
      return 2
    let real ← match Json.parse line with
      | .ok j => pure j
      | .error e => IO.eprintln s!"difftest: {e}"; return 2
    tested := tested + 1
    match Core.Lexer.lexList D.lexer t with
    | .error _ => rejected := rejected + 1
    | .ok ts =>
      let model := tokensJson (D.normalize ts)
      let realToks := real.getObjVal? "tokens" |>.toOption
      if realToks != some model then
        mismatches := mismatches + 1
        IO.println s!"MISMATCH  text {repr (str t)}"
        IO.println s!"    model: {model.compress}"
        IO.println s!"    real:  {line}"
        if mismatches ≥ o.maxMismatches then break
  stdin.flush
  IO.println s!"difftest: consumer {D.name}: {tested} texts ({rejected} rejected by the model), {mismatches} mismatches (seed {o.seed})"
  return if mismatches == 0 then 0 else 1

def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  initSearchPath (← findSysroot)
  if o.consumer then
    let env ← importModules #[{ module := o.module }] {}
    return ← runConsumer o env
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
    else if info.type == mkConst ``Fmt.SiteSpec then
      (evalAs1 Fmt.SiteSpec env o.decl).map fun spec =>
        (spec.name, (spec.guards[o.hole]?).map fmtModelAnswer)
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
