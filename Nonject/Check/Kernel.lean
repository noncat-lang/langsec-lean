import Lean
import Nonject.Fmt.Spec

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
`Nonject.Examples.Kernel`) to keep it.

For a counterexample, the tool takes the two value sets the search found (harmless and
with the attack) and has the kernel check `¬ s.Sound` with
`SiteSpec.not_sound_of_refutes s v v'` (for an inner site, `SiteSpec.not_sound_at`):
two lexings, not the search. If the difference shows only in what the consumer's parser
makes of the tokens (`Format.normalize`), it checks `¬ s.SoundNorm` instead
(`SiteSpec.not_soundNorm_of_refutes`, `SiteSpec.not_soundNorm_at`).
-/

namespace Nonject.Check

open Lean Meta

/-- The theorem `f h`, where `f`'s hypothesis `h` is a closed boolean equation `b = true`,
proved as `decide +kernel` proves it: `of_decide_eq_true (Eq.refl true)`. -/
def decideDecl (thm : Name) (f : Expr) : MetaM Declaration := do
  let .forallE _ hyp type _ ← whnfR (← inferType f)
    | throwError "unexpected type: {← inferType f}"
  -- `hyp` is `b = true`; its instance is the one `decide` finds.
  let some (_, lhs, rhs) := hyp.eq? | throwError "unexpected hypothesis: {hyp}"
  let inst := mkApp2 (mkConst ``instDecidableEqBool) lhs rhs
  let h := mkApp3 (mkConst ``of_decide_eq_true) hyp inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  return .thmDecl { name := thm, levelParams := [], type, value := mkApp f h }

/-- A value as a Lean term. -/
def valExpr : Fmt.Val → Expr
  | .nil => mkConst ``Fmt.Val.nil
  | .str x k => mkApp2 (mkConst ``Fmt.Val.str) (toExpr x) (valExpr k)
  | .rep i k => mkApp2 (mkConst ``Fmt.Val.rep) (valExpr i) (valExpr k)
  | .inil => mkConst ``Fmt.Val.inil
  | .icons x r => mkApp2 (mkConst ``Fmt.Val.icons) (valExpr x) (valExpr r)

/-- The kernel's recursion limit, as `set_option maxRecDepth 100000` in a module. -/
def kernelMaxRecDepth : USize := 100000

/-- States a theorem in `MetaM` and has the kernel check it. The result is the time the
kernel took (ms), or its error. -/
def kernelRun (env : Environment) (decl : MetaM Declaration) : IO (Except String Nat) := do
  let ctx : Lean.Core.Context := { fileName := "<nonject>", fileMap := default, maxRecDepth := 100000 }
  let d? ← try
      let (d, _) ← (decl.run' {} {}).toIO ctx { env }
      pure (Except.ok d)
    catch e => pure (Except.error s!"cannot state the theorem: {e}")
  match d? with
  | .error e => return .error e
  | .ok d =>
    let t0 ← IO.monoMsNow
    match env.addDeclCore 0 kernelMaxRecDepth d none with
    | .ok _ => return .ok ((← IO.monoMsNow) - t0)
    | .error e => return .error (← (e.toMessageData {}).toString)

/-- Checks `decl.Sound` in the kernel (`SiteSpec.sound_of_isProved`). -/
def kernelCheck (env : Environment) (decl : Name) : IO (Except String Nat) :=
  kernelRun env do
    decideDecl (decl.str "_kernelSound")
      (← mkAppM ``Fmt.SiteSpec.sound_of_isProved #[mkConst decl])

/-- Checks in the kernel that the values `v`, `v'` refute (R) for `decl`
(`SiteSpec.not_sound_of_refutes`), or for its inner site along `path`
(`SiteSpec.not_sound_at`). With `norm`: that they refute `SoundNorm`. -/
def kernelRefute (env : Environment) (decl : Name) (path : List Nat) (v v' : Fmt.Val)
    (norm : Bool := false) : IO (Except String Nat) :=
  kernelRun env do
    let f ← if path.isEmpty then
        mkAppM (if norm then ``Fmt.SiteSpec.not_soundNorm_of_refutes
          else ``Fmt.SiteSpec.not_sound_of_refutes) #[mkConst decl, valExpr v, valExpr v']
      else
        mkAppM (if norm then ``Fmt.SiteSpec.not_soundNorm_at
          else ``Fmt.SiteSpec.not_sound_at) #[mkConst decl, toExpr path, valExpr v, valExpr v']
    decideDecl (decl.str "_kernelInsecure") f

/-- The theorem a user can keep, as Lean source. -/
def keepSound (decl : Name) : String :=
  s!"theorem {decl.componentsRev.headD decl}_sound : {decl}.Sound :=\n" ++
  "  Nonject.Fmt.SiteSpec.sound_of_isProved _ (by decide +kernel)"

def keepRefute (decl : Name) (path : List Nat) (v v' : Fmt.Val) (norm : Bool := false) :
    String :=
  let name := decl.componentsRev.headD decl
  let sound := if norm then "SoundNorm" else "Sound"
  let lemma := if norm then "not_soundNorm" else "not_sound"
  if path.isEmpty then
    s!"theorem {name}_insecure : ¬ {decl}.{sound} :=\n" ++
    s!"  Nonject.Fmt.SiteSpec.{lemma}_of_refutes _\n    {v.toLean}\n    {v'.toLean}\n" ++
    "    (by decide +kernel)"
  else
    s!"theorem {name}_insecure : ∃ t, {decl}.innerPath? {path} = some t ∧ ¬ t.{sound} :=\n" ++
    s!"  Nonject.Fmt.SiteSpec.{lemma}_at _ {path}\n    {v.toLean}\n    {v'.toLean}\n" ++
    "    (by decide +kernel)"

end Nonject.Check
