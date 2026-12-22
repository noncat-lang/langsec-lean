import LangSec

/-!
Specifications whose compiled code and whose definitions disagree (`implemented_by`).
Without `--kernel`, `kernelMismatch` is reported as proved and `kernelMismatchCx` as a
counterexample; `lake exe check --kernel` must confirm neither. Built and checked by
`scripts/test-check.sh`.
-/

open LangSec LangSec.Fmt LangSec.Fmt.Blocks

/-- `.raw` for the kernel, `ls -b` when compiled. -/
@[implemented_by Coreutils.lsB]
def lyingGuard : Guard := .raw

/-- `ls | wc -l` with the guard above. -/
def kernelMismatch : SiteSpec where
  name := "ls | wc -l, guard with implemented_by"
  fmt := Coreutils.lines.format
  parts := [.terminated "\n" [.hole lyingGuard]]

/-- `.raw` when compiled. -/
def rawGuard : Guard := .raw

/-- `ls -b` for the kernel, `.raw` when compiled. -/
@[implemented_by rawGuard]
def lyingEscaper : Guard := Coreutils.lsB

/-- `ls | wc -l` with the guard above: the compiled search finds `a\nb`, which `ls -b`
writes as `a\\nb`, one line. -/
def kernelMismatchCx : SiteSpec where
  name := "ls -b | wc -l, escaper with implemented_by"
  fmt := Coreutils.lines.format
  parts := [.terminated "\n" [.hole lyingEscaper]]
