import Lean
import LangSec.Spec

/-!
# Evaluating site specifications from compiled modules
-/

namespace LangSec.Check

open Lean

unsafe def evalSpecUnsafe (env : Environment) (n : Name) : Except String SiteSpec :=
  env.evalConst SiteSpec {} n

/-- The value of the declaration `n` of type `LangSec.SiteSpec`. -/
@[implemented_by evalSpecUnsafe]
opaque evalSpec (env : Environment) (n : Name) : Except String SiteSpec

end LangSec.Check
