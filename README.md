# LangSec

A Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used only as the proof language; the software being
checked can be written in any language. See [`docs/design.md`](docs/design.md).

Status:

- done: the SQL lexer model for PostgreSQL and MySQL (`LangSec/Sql/Lexer.lean`),
  tested against cases from the database documentation (`LangSecTest/`);
- not done yet: table encoders, query sites, `lake exe check`, the differential
  test, the agent skill, the demos.

## Build

```sh
lake build --wfail       # builds and runs the tests; warnings (including `sorry`) fail the build
lake exe axiom-audit     # fails if any LangSec declaration uses sorry or a non-standard axiom
```

Lean version: see `lean-toolchain`. No Mathlib, no Batteries; the only
dependency is `plausible`, for random counterexample search.
