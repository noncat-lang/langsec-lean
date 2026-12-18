# LangSec

A Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used only as the proof language; the software being
checked can be written in any language. See [`docs/design.md`](docs/design.md).

Status:

- done: the SQL lexer model for PostgreSQL and MySQL (`LangSec/Sql/Lexer.lean`),
  tested against cases from the database documentation (`LangSecTest/`);
- done: replacement-table encoders (`LangSec/Encoder/Table.lean`) with a generic
  proof that every table passing a decidable check is safe for string literals
  (`Table.stringSafe`), and real-world tables with proofs and counterexamples
  (`LangSec/Encoder/Examples.lean`, `LangSecTest/Encoder/Table.lean`);
- done: validators for number contexts (`LangSec/Validator/Number.lean`): the
  `NumSafe` property, a digits validator proved safe, and a proof that a number
  context without a validator is unsafe;
- done: query sites (`LangSec/Site.lean`): `analyze` works out the context of
  every hole from the lexer model, and `analyze_sound` proves syntactic
  confinement: the query lexes to the skeleton with each hole filled by its value.
  `LangSec/Examples/Sites.lean` proves a two-hole query injection-free for all
  values;
- not done yet: `lake exe check`, the differential test, the agent skill, the
  demos.

## Build

```sh
lake build --wfail       # builds and runs the tests; warnings (including `sorry`) fail the build
lake exe axiom-audit     # fails if any LangSec declaration uses sorry or a non-standard axiom
```

Lean version: see `lean-toolchain`. No Mathlib, no Batteries; the only
dependency is `plausible`, for random counterexample search.
