import Nonject

/-!
A specification whose compiled code and whose definition disagree: the compiled
`check` runs `ls -b` as the guard (`implemented_by`), the kernel sees `.raw`. Without
`--kernel` the site is reported as proved; `lake exe check --kernel` must not confirm
it. Built and checked by `scripts/test-check.sh`.
-/

open Nonject Nonject.Fmt Nonject.Fmt.Blocks

/-- `.raw` for the kernel, `ls -b` when compiled. -/
@[implemented_by Coreutils.lsB]
def lyingGuard : Guard := .raw

/-- `ls | wc -l` with the guard above. -/
def kernelMismatch : SiteSpec where
  name := "ls | wc -l, guard with implemented_by"
  fmt := Coreutils.lines.format
  parts := [.terminated "\n" [.hole lyingGuard]]
