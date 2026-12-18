import LangSec

/-!
# `lake exe check`

Will report, for each query site: proved, counterexample, or not checkable,
as human-readable text and as JSON (see `docs/design.md`, §7).
-/

def main : IO UInt32 := do
  IO.eprintln "check: not implemented yet"
  return 1
