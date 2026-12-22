import Lean
import Nonject
import Nonject.Check.Axioms
import Nonject.Check.Eval
import Nonject.Check.Kernel

/-!
# `lake exe check`

```
lake exe check [--json] [--kernel] Module...
```

Finds every declaration of type `Nonject.Fmt.SiteSpec` defined in the given modules
(which must be built first) and reports, for each site:

* `PROVED`: `SiteSpec.verdict` is `proved`, which by `SiteSpec.verdict_sound`
  means syntactic confinement for every value the guards let through;
* `COUNTEREXAMPLE`: a value whose query does not lex as intended, with the query
  and its tokens;
* `NOT PROVED`: with the reason;
* `REJECTED`: the specification depends on `sorry` or on an axiom other than
  Lean's standard ones (for example, an encoder "proved" with `sorry`).

The verdict is computed by running `SiteSpec.verdict`, the same function the
soundness theorem is about.

With `--kernel`, every proved site is also checked by the Lean kernel
(`Check.kernelCheck`): the kernel evaluates `s.verdict.isProved` itself and accepts
the theorem `s.Sound`, so the verdict no longer rests on the compiled code. A site
the kernel does not confirm is reported as not proved. This takes from under a
second to some ten seconds per site, and a few GB of memory for the larger blocks.

Exit code: 0 if every site is proved, 1 otherwise, 2 on a usage error.
-/

namespace Nonject.Check

open Lean Nonject

def str (cs : List Char) : String := String.ofList cs

/-- The replacements a lossy codec makes: `(c, d)`, `c` is read back as `d`. -/
def substs : Core.Codec → List (Char × Char)
  | .table t => t.subst
  | .comp i o => substs i ++ o.subst
  | .after k o => substs k ++ substs o
  | .esc _ t => t.subst

/-- The result for one site. -/
structure Report where
  decl : Name
  name : String
  dialect : String
  status : String
  /-- Detail lines for the text report. -/
  details : List String
  /-- Extra fields for the JSON report. -/
  fields : List (String × Json)

def Report.proved (r : Report) : Bool := r.status == "proved"

def Report.toJson (r : Report) : Json :=
  Json.mkObj ([("decl", Json.str r.decl.toString), ("name", Json.str r.name),
    ("dialect", Json.str r.dialect), ("status", Json.str r.status)] ++ r.fields)

def Report.toText (r : Report) : String :=
  let label := match r.status with
    | "proved" => "PROVED"
    | "counterexample" => "COUNTEREXAMPLE"
    | "not-proved" => "NOT PROVED"
    | "no-contract" => "NOT PROVED (no contract)"
    | _ => "REJECTED"
  let head := s!"{label}  {r.name}  [{r.decl}]"
  "\n".intercalate (head :: r.details.map ("    " ++ ·))

/-- The report for a site of design version 2 (`Nonject.Fmt.SiteSpec`). -/
def reportFmt (decl : Name) (s : Fmt.SiteSpec) (forbidden : Array Name) : Report :=
  let F := s.fmt
  let toksText (ts : List F.L.Tok) : String :=
    if ts.isEmpty then "(no tokens)" else " ".intercalate (ts.map F.tokText)
  let outText : Except F.L.Err (List F.L.Tok) → String
    | .ok ts => toksText ts
    | .error e => s!"lexer error: {F.errText e}"
  let base : Report :=
    { decl, name := s.name, dialect := F.name, status := "", details := [], fields := [] }
  let assumed := (match s.contract with
    | .assumed why => [s!"assumed consumer: {why}"]
    | _ => []) ++ s.hints.map ("hint: " ++ ·)
  if !forbidden.isEmpty then
    let axs := forbidden.toList.map toString
    { base with
      status := "rejected"
      details := [s!"depends on: {", ".intercalate axs}"]
      fields := [("axioms", Json.arr (axs.map Json.str).toArray)] }
  else
    match s.verdict with
    | .proved A =>
      let v := Fmt.SiteSpec.valsFor (fun _ => "<value>".toList) 1 s.tmpl
      let opaques := (Fmt.holesOf s.plainTmpl).filterMap fun h => match h.role with
        | .opaque r => some s!"hole {h.idx} is opaque: {r}"
        | _ => none
      let nested := s.nests.map fun n => s!"hole {n.hole}: inner site ({n.fmt.name}) proved"
      let lossy := (Fmt.holesOf s.plainTmpl).filterMap fun h =>
        let ps := (h.guard.bs.flatMap fun b => substs b.codec).eraseDups
        if ps.isEmpty then none else
          let targets := (ps.map Prod.snd).eraseDups
          let groups := targets.map fun d =>
            let cs := (ps.filter (·.2 == d)).map Prod.fst
            let shown := ", ".intercalate ((cs.take 3).map fun c => toString (repr c))
            let more := if cs.length > 3 then s!" and {cs.length - 3} more" else ""
            s!"{shown}{more} read back as {repr d}"
          some s!"hole {h.idx} is lossy: {"; ".intercalate groups}"
      let notes := assumed ++ lossy ++ opaques ++ nested
      { base with
        status := "proved"
        details := s!"tokens (one item per list): {toksText (A.expected (Fmt.guardSem F).read v)}" :: notes
        fields := notes.map fun a => ("note", Json.str a) }
    | .counterexample cx =>
      { base with
        status := "counterexample"
        details := [s!"hole:     {cx.hole}", s!"value:    {repr (str cx.value)}",
          s!"text:     {repr (str cx.text)}", s!"lexes to: {outText cx.outcome}",
          s!"expected: {toksText cx.intended}"] ++ assumed
        fields := [("hole", Json.num cx.hole), ("value", Json.str (str cx.value)),
          ("query", Json.str (str cx.text)), ("lexesTo", Json.str (outText cx.outcome)),
          ("expected", Json.str (toksText cx.intended))] }
    | .notProved reason =>
      { base with
        status := "not-proved"
        details := reason :: assumed
        fields := [("reason", Json.str reason)] }
    | .noContract reason =>
      { base with
        status := "no-contract"
        details := reason :: assumed
        fields := [("reason", Json.str reason)] }
    | .innerCounterexample hole detail =>
      { base with
        status := "counterexample"
        details := [s!"inner site of hole {hole}: {detail}"]
        fields := [("hole", Json.num hole), ("inner", Json.str detail)] }

def reportOf (env : Environment) (decl : Name) (forbidden : Array Name) : Except String Report :=
  (evalAs1 Fmt.SiteSpec env decl).map fun spec => reportFmt decl spec forbidden

/-- Adds the kernel's check of `r.decl.Sound` to the report of a proved site. -/
def withKernel (env : Environment) (r : Report) : IO Report := do
  match ← kernelCheck env r.decl with
  | .ok ms =>
    return { r with
      details := r.details ++ [s!"kernel: {r.decl}.Sound checked ({ms} ms)"]
      fields := r.fields ++ [("kernel", Json.str "checked"), ("kernelMs", Json.num ms)] }
  | .error e =>
    let first := (e.splitOn "\n").headD e
    let reason := s!"the kernel did not confirm the verdict ({first}): the compiled code \
      and the definitions differ (implemented_by, extern), or the kernel hit a limit"
    return { r with
      status := "not-proved"
      details := [reason]
      fields := [("reason", Json.str reason), ("kernel", Json.str "failed"),
        ("kernelError", Json.str e)] }

def usage : String :=
  "usage: lake exe check [--json] [--kernel] Module...\n" ++
  "Checks every site specification (Nonject.Fmt.SiteSpec) defined in the given\n" ++
  "(built) modules. --kernel: also check each proved site in the Lean kernel."

def run (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let kernel := args.contains "--kernel"
  let flags := ["--json", "--kernel"]
  if let some a := args.find? fun a => a.startsWith "-" && !flags.contains a then
    IO.eprintln s!"check: unknown option {a}\n{usage}"
    return 2
  let mods := (args.filter (!flags.contains ·)).map String.toName
  if mods.isEmpty then
    IO.eprintln usage
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }).toArray {}
  let mut decls : Array Name := #[]
  for (declName, info) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? declName | continue
    unless mods.contains env.header.moduleNames[modIdx.toNat]! do continue
    if declName.isInternal then continue
    if info.type == mkConst ``Fmt.SiteSpec then decls := decls.push declName
  decls := decls.qsort (·.toString < ·.toString)
  if decls.isEmpty then
    IO.eprintln s!"check: no site specification found in {mods}"
    return 2
  let mut reports : Array Report := #[]
  for decl in decls do
    let forbidden ← forbiddenAxioms env decl
    match reportOf env decl forbidden with
    | .ok r =>
      let r ← if kernel && r.proved then withKernel env r else pure r
      reports := reports.push r
    | .error e =>
      reports := reports.push
        { decl, name := decl.toString, dialect := "", status := "not-proved",
          details := [s!"cannot evaluate: {e}"], fields := [("reason", Json.str e)] }
  if json then
    IO.println (Json.arr (reports.map (·.toJson))).pretty
  else
    for r in reports do IO.println r.toText
    let proved := (reports.filter (·.proved)).size
    IO.println s!"\n{proved} of {reports.size} sites proved"
  return if reports.all (·.proved) then 0 else 1

end Nonject.Check

def main (args : List String) : IO UInt32 := Nonject.Check.run args
