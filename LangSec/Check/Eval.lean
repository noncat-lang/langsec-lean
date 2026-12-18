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

unsafe def evalAsUnsafe (α : Type) (env : Environment) (n : Name) : Except String α :=
  env.evalConst α {} n

/-- The value of the declaration `n`, of type `α`. -/
@[implemented_by evalAsUnsafe]
opaque evalAs (α : Type) (env : Environment) (n : Name) : Except String α

end LangSec.Check
