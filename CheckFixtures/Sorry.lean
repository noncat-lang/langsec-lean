import Nonject

/-!
A specification that depends on `sorry`. `lake exe check` must reject it. Not part of
the default build (it would fail `--wfail`); built and checked by
`scripts/test-check.sh`.
-/

open Nonject Nonject.Fmt

/-- The guard is taken from a list "proved" non-empty with `sorry`. -/
def sorrySite : SiteSpec where
  name := "guard chosen with a proof by sorry"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole ([Guard.raw].head (by sorry)), "'"]
