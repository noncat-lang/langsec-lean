import Lean
import LangSec

/-!
# `lake exe axiom-audit`

Checks every declaration defined in a `LangSec` module and fails if one of them
depends on `sorry` or on an axiom other than Lean's standard ones.
-/

open Lean

/-- The axioms a proof in this package may use. -/
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Whether `mod` is `LangSec` or one of its submodules, excluding the audit tools themselves. -/
def isAuditedModule (mod : Name) : Bool :=
  (`LangSec).isPrefixOf mod && !(`LangSec.AxiomAudit).isPrefixOf mod
    && !(`LangSec.Check).isPrefixOf mod

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LangSec }] {}
  let mut bad : Array (Name × Array Name) := #[]
  let mut count := 0
  for (declName, _) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? declName | continue
    let mod := env.header.moduleNames[modIdx.toNat]!
    unless isAuditedModule mod do continue
    if declName.isInternal then continue
    count := count + 1
    let (axioms, _) ← (collectAxioms declName : CoreM (Array Name)).toIO
      { fileName := "<axiom-audit>", fileMap := default } { env }
    let forbidden := axioms.filter (!allowedAxioms.contains ·)
    unless forbidden.isEmpty do
      bad := bad.push (declName, forbidden)
  for (declName, axioms) in bad do
    IO.eprintln s!"{declName} depends on {axioms.toList}"
  if bad.isEmpty then
    IO.println s!"axiom-audit: {count} declarations checked, all use only standard axioms"
    return 0
  else
    IO.eprintln s!"axiom-audit: {bad.size} declarations use sorry or non-standard axioms"
    return 1
