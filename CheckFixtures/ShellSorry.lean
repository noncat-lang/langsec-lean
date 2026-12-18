import LangSec.Shell.Lang

/-!
A shell specification whose encoder is "proved" safe with `sorry`. `lake exe check`
must reject it; see `CheckFixtures/Sorry.lean`.
-/

open LangSec LangSec.Shell

def sorryShellSite : Shell.SiteSpec where
  name := "identity encoder claimed safe with sorry"
  pre := "ls "
  holes := [(.encoder .none id sorry, "")]
