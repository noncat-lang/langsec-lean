# LangSec

A Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used only as the proof language; the software being
checked can be written in any language. See [`docs/design.md`](docs/design.md).

Status: scaffold only. Nothing is implemented yet.

## Build

```sh
lake build --wfail       # warnings (including `sorry`) fail the build
lake exe axiom-audit     # fails if any LangSec declaration uses sorry or a non-standard axiom
```

Lean version: see `lean-toolchain`. No Mathlib, no Batteries; the only
dependency is `plausible`, for random counterexample search.
