import Lean
import LangSec.Fmt.Spec

/-!
# Kernel checks for `lake exe check --kernel`

For a site `s` whose compiled verdict is `proved`, the tool builds the theorem
`s.Sound` with the proof that `decide +kernel` writes:

```
SiteSpec.sound_of_isProved s (of_decide_eq_true (Eq.refl true))
```

and hands it to the Lean kernel (`Environment.addDeclCore`). The kernel accepts it
only if it evaluates `s.verdict.isProved` to `true` itself, so a site it confirms
no longer depends on the compiled `SiteSpec.verdict` (nor on `implemented_by`). The
theorem is not saved: put the same two lines into a module (as in
`LangSec.Examples.Kernel`) to keep it.
-/

namespace LangSec.Check

open Lean Meta

/-- The theorem `thm : decl.Sound`, proved as `decide +kernel` proves it. -/
def kernelDecl (decl thm : Name) : MetaM Declaration := do
  let f ← mkAppM ``Fmt.SiteSpec.sound_of_isProved #[mkConst decl]
  let .forallE _ hyp type _ ← whnfR (← inferType f)
    | throwError "unexpected type of SiteSpec.sound_of_isProved"
  -- `hyp` is `s.verdict.isProved = true`; its instance is the one `decide` finds.
  let some (_, lhs, rhs) := hyp.eq? | throwError "unexpected hypothesis of SiteSpec.sound_of_isProved"
  let inst := mkApp2 (mkConst ``instDecidableEqBool) lhs rhs
  let h := mkApp3 (mkConst ``of_decide_eq_true) hyp inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let value := mkApp f h
  return .thmDecl { name := thm, levelParams := [], type, value }

/-- The kernel's recursion limit, as `set_option maxRecDepth 100000` in a module. -/
def kernelMaxRecDepth : USize := 100000

/-- Checks `decl.Sound` in the kernel. The result is the time it took (ms), or the
kernel's error. -/
def kernelCheck (env : Environment) (decl : Name) : IO (Except String Nat) := do
  let thm := decl.str "_kernelSound"
  let ctx : Lean.Core.Context := { fileName := "<langsec>", fileMap := default, maxRecDepth := 100000 }
  let d? ← try
      let (d, _) ← ((kernelDecl decl thm).run' {} {}).toIO ctx { env }
      pure (Except.ok d)
    catch e => pure (Except.error s!"cannot state the theorem: {e}")
  match d? with
  | .error e => return .error e
  | .ok d =>
    let t0 ← IO.monoMsNow
    match env.addDeclCore 0 kernelMaxRecDepth d none with
    | .ok _ => return .ok ((← IO.monoMsNow) - t0)
    | .error e => return .error (← (e.toMessageData {}).toString)

end LangSec.Check
