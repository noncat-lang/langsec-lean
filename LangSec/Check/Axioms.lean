import Lean

/-!
# Axiom checks shared by the command-line tools
-/

namespace LangSec.Check

open Lean

/-- The axioms a proof may use: Lean's standard ones. -/
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The axioms `declName` depends on that are not allowed (`sorryAx` included). -/
def forbiddenAxioms (env : Environment) (declName : Name) : IO (Array Name) := do
  let (axioms, _) ← (collectAxioms declName : CoreM (Array Name)).toIO
    { fileName := "<langsec>", fileMap := default } { env }
  return axioms.filter (!allowedAxioms.contains ·)

end LangSec.Check
