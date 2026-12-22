import Nonject

/-!
A shell specification that depends on `sorry`. `lake exe check` must reject it; see
`CheckFixtures/Sorry.lean`.
-/

open Nonject Nonject.Fmt

def sorryShellSite : SiteSpec where
  name := "guard chosen with a proof by sorry"
  fmt := Blocks.Sh.command.format
  parts := ["ls ", .hole ([Blocks.Sh.shlexQuote].head (by sorry))]
