import Lean
import Nonject
import Nonject.Check.Axioms

/-!
# `lake exe axiom-audit`

Checks every declaration defined in a `Nonject` module and fails if one of them
depends on `sorry` or on an axiom other than Lean's standard ones.
-/

open Lean

/-- Whether `mod` is `Nonject` or one of its submodules, excluding the audit tools themselves. -/
def isAuditedModule (mod : Name) : Bool :=
  (`Nonject).isPrefixOf mod && !(`Nonject.AxiomAudit).isPrefixOf mod
    && !(`Nonject.Check).isPrefixOf mod

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Nonject }] {}
  let mut bad : Array (Name × Array Name) := #[]
  let mut count := 0
  for (declName, _) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? declName | continue
    let mod := env.header.moduleNames[modIdx.toNat]!
    unless isAuditedModule mod do continue
    if declName.isInternal then continue
    count := count + 1
    let forbidden ← Nonject.Check.forbiddenAxioms env declName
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
