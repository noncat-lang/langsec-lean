import Lean
import Nonject
import Nonject.Check.Eval

/-!
# `lake exe difftest`

```
lake exe difftest [--superset] [--count N] [--seed S] [--max-mismatches K] Module Decl Hole -- Command...
```

Compares the real encoder or validator of one hole with its Lean model.

* `Module`, `Decl`: the built module and the `Nonject.Fmt.SiteSpec` declaration in it;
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

The inputs: `N` typical attacks and random texts (default 1000), and besides them pairs
of the characters the guard treats specially, `\r\n` always among them
(`DiffTest.guardInputs`).

Exit code: 0 if every answer matches the model, 1 on a mismatch, 2 on a usage
or protocol error.

## Guards that accept more than the code

With `--superset`, a value the model lets through and the code rejects is counted and
the first ones are shown, but it is not a mismatch: the theorem holds for every value the
guard lets through, so also for the fewer values of the code. A value the code accepts
and the model rejects stays a mismatch, and so does another output.

## Whole sites

```
lake exe difftest --site [--superset] [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command...
```

Compares the text the program builds with the text of the whole site: the constant text
and the order of the holes too, not only a guard. The adapter calls the real function that
builds the text:

* request: `{"inputs": ["<value of the first hole>", ...]}`, the holes from left to right;
  a nested site (`Part.nest`) counts with its own holes;
* answer: `{"text": "<the text the program built>"}`, or `{"reject": true}` if the program
  rejects a value.

Sites with `join` or `terminated` are not supported (exit code 2). If model and code never
both write a text, nothing was compared, and the exit code is 1.

## Consumers

```
lake exe difftest --consumer [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command...
```

Compares a consumer's real parser with its model, a `Nonject.Fmt.Desc.Desc`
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

namespace Nonject.Check.DiffTest

open Lean Nonject Nonject.DiffTest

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

def siteAnswerText : Answer → String
  | .output s => s!"text {repr (str s)}"
  | .accept _ => "rejected"

/-- Parse the adapter's answer line for a whole site. -/
def parseSiteAnswer (line : String) : Except String Answer := do
  let j ← Json.parse line
  match j.getObjValAs? String "text", j.getObjValAs? Bool "reject" with
  | .ok s, _ => return .output s.toList
  | _, .ok true => return .accept false
  | _, _ => throw s!"expected {"{"}\"text\": ...{"}"} or {"{"}\"reject\": true{"}"}, got: {line}"

structure Options where
  consumer : Bool := false
  site : Bool := false
  superset : Bool := false
  count : Nat := 1000
  seed : UInt64 := 1
  maxMismatches : Nat := 10
  module : Name := .anonymous
  decl : Name := .anonymous
  hole : Nat := 0
  command : List String := []

def usage : String :=
  "usage: lake exe difftest [--superset] [--count N] [--seed S] [--max-mismatches K] Module Decl Hole -- Command...\n" ++
  "       lake exe difftest --site [--superset] [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command...\n" ++
  "       lake exe difftest --consumer [--count N] [--seed S] [--max-mismatches K] Module Decl -- Command..."

def parseArgs : List String → Options → Except String Options
  | "--consumer" :: rest, o => parseArgs rest { o with consumer := true }
  | "--site" :: rest, o => parseArgs rest { o with site := true }
  | "--superset" :: rest, o => parseArgs rest { o with superset := true }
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
    if !o.consumer && !o.site then throw usage
    if o.consumer && (o.site || o.superset) then
      throw "--consumer cannot be combined with --site or --superset"
    if cmd.isEmpty then throw "missing adapter command after --"
    return { o with module := m.toName, decl := d.toName, command := cmd }
  | m :: d :: h :: "--" :: cmd, o => do
    if o.consumer || o.site then throw usage
    let some h := h.toNat? | throw s!"hole: not a number: {h}"
    if cmd.isEmpty then throw "missing adapter command after --"
    return { o with module := m.toName, decl := d.toName, hole := h, command := cmd }
  | _, _ => throw usage

/-- The model's answer for a Fmt guard. -/
def fmtModelAnswer (g : Fmt.Guard) (v : List Char) : Answer :=
  let validator := !g.rewrites && g.bs.all fun b => b.pre.isEmpty && b.post.isEmpty && b.codec == .id
  if validator then .accept (g.branchFor v).isSome
  else match g.branchFor v with
    | some _ => .output (g.encode v)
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

/-- One request to the adapter, and the model's answer. -/
structure Case where
  request : Json
  shown : String
  model : Answer

def holeCases (o : Options) (g : Fmt.Guard) : List Case :=
  (guardInputs g o.seed o.count).map fun v =>
    { request := Json.mkObj [("input", Json.str (str v))]
      shown := s!"input {repr (str v)}"
      model := fmtModelAnswer g v }

def siteCases (o : Options) (F : Fmt.Format) (parts : List Fmt.Part) : Except String (List Case) :=
  match siteHoles F parts with
  | none => .error "--site does not support join and terminated"
  | some hs => .ok <| (siteInputs hs o.seed o.count).map fun vs =>
    { request := Json.mkObj [("inputs", Json.arr (vs.map (Json.str ∘ str)).toArray)]
      shown := s!"inputs {repr (vs.map str)}"
      model := siteAnswer parts vs }

/-- Sends the cases to the adapter and reports the differences. -/
def runCases (o : Options) (name : String) (cases : List Case) : IO UInt32 := do
  let some cmd := o.command.head? | return 2
  let child ← IO.Process.spawn
    { cmd, args := o.command.tail.toArray, stdin := .piped, stdout := .piped, stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let (parse, answerText) :=
    if o.site then (parseSiteAnswer, siteAnswerText) else (parseAnswer, answerText)
  let mut tested := 0
  let mut mismatches := 0
  -- Values only the model lets through, and cases where both write a text.
  let mut onlyModel := 0
  let mut texts := 0
  for c in cases do
    stdin.putStrLn c.request.compress
    stdin.flush
    let line ← child.stdout.getLine
    if line.isEmpty then
      IO.eprintln s!"difftest: the adapter closed its output after {tested} inputs"
      return 2
    let real ← match parse line with
      | .ok a => pure a
      | .error e => IO.eprintln s!"difftest: {e}"; return 2
    tested := tested + 1
    if real != .accept false && c.model != .accept false then texts := texts + 1
    if real == c.model then continue
    let harmless := c.model.onlyModel real
    if harmless then onlyModel := onlyModel + 1
    if o.superset && harmless then
      if onlyModel ≤ 3 then IO.println s!"only the model accepts  {c.shown}"
    else
      mismatches := mismatches + 1
      IO.println s!"MISMATCH  {c.shown}"
      IO.println s!"    model: {answerText c.model}"
      IO.println s!"    real:  {answerText real}"
      if mismatches ≥ o.maxMismatches then break
  stdin.flush
  let more := if onlyModel == 0 then "" else
    if o.superset then s!", {onlyModel} accepted only by the model"
    else s!" ({onlyModel} accepted only by the model, see --superset)"
  let both := if o.site then s!" ({texts} texts compared)" else ""
  IO.println s!"difftest: {name}: {tested} inputs{both}, {mismatches} mismatches{more} (seed {o.seed})"
  if mismatches != 0 then return 1
  if o.site && texts == 0 then
    IO.println "difftest: no text was compared: the model or the code rejects every input"
    return 1
  return 0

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
  unless info.type == mkConst ``Fmt.SiteSpec do
    IO.eprintln s!"difftest: cannot evaluate {o.decl}: not a site specification"; return 2
  -- The site's name and the cases of the hole or of the whole site.
  let cases : Except String (String × Except String (List Case)) :=
    (evalAs1 Fmt.SiteSpec env o.decl).map fun spec =>
      if o.site then (s!"{spec.name}, whole site", siteCases o spec.fmt spec.parts)
      else (s!"{spec.name}, hole {o.hole}", match spec.guards[o.hole]? with
        | some g => .ok (holeCases o g)
        | none => .error s!"no hole {o.hole}")
  match cases with
  | .error e => IO.eprintln s!"difftest: cannot evaluate {o.decl}: {e}"; return 2
  | .ok (name, .error e) => IO.eprintln s!"difftest: {name}: {e}"; return 2
  | .ok (name, .ok cs) => runCases o name cs

end Nonject.Check.DiffTest

def main (args : List String) : IO UInt32 := Nonject.Check.DiffTest.run args
