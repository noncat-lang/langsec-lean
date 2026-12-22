import Lean.Elab.Term
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Eval
import Lean.Util.ShareCommon
import Nonject.Fmt.Desc

/-!
# Descriptions as literals, for the kernel

A description built with `Fmt.build` computes its state table: it numbers the states
of a structured type and maps every transition to a number. Compiled code does that in
an instant; the kernel, which evaluates `decide`, would redo it for every state it
looks at, and for a large block (HTML: 2246 states) that takes minutes per verdict.

`states_of% d` evaluates the description `d` when the module is compiled and puts its
state table into the term as a literal. A block defined with it is that literal: the
kernel reads the states, it does not build them. Compiled code runs the built
description instead (`implemented_by`), so that the literal is not compiled as well;
the literal is what that compiled code returned when the module was built, so the
two are the same table by construction. The theorems are about the literal.
-/

namespace Nonject.Fmt.Desc

open Lean Elab Term Meta

deriving instance ToExpr for Tok
deriving instance ToExpr for Out
deriving instance ToExpr for Act
deriving instance ToExpr for EndAct
deriving instance ToExpr for StateD

/-- The state table of a description, evaluated now, as a literal. -/
elab "states_of% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Desc))
  let d ← unsafe evalExpr Desc (mkConst ``Desc) e
  -- Equal parts (the same character lists in many states) become one shared term.
  return ShareCommon.shareCommon'
    (mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``StateD) (toExpr d.states.toList))

/-- The start state of a description, evaluated now, as a literal. -/
elab "init_of% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Desc))
  let d ← unsafe evalExpr Desc (mkConst ``Desc) e
  return toExpr d.init

end Nonject.Fmt.Desc
