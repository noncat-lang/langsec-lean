import LangSec.Spec

/-!
A specification whose encoder is "proved" safe with `sorry`. `lake exe check`
must reject it. Not part of the default build (it would fail `--wfail`); built
and checked by `scripts/test-check.sh`.
-/

open LangSec LangSec.Sql

def sorrySite : SiteSpec where
  name := "identity encoder claimed safe with sorry"
  dialect := .postgres
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.encoder '\'' id sorry, "'")]
