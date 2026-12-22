# nonject

A Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used only as the proof language; the software being
checked can be written in any language. See [`docs/design.md`](docs/design.md).

nonject covers one part of [language-theoretic security (LangSec)](http://langsec.org/):
injection freedom of the text a program builds and another system parses. LangSec as
a whole is much broader; in particular, it is also about how programs recognize and
validate their own input. The name is short for *non-injection*; the Lean modules and
the namespace are called `Nonject`.

The statement nonject proves for a site: for every value the program's guards let
through, the consumer of the text (a database, a shell, a browser, or other code
such as `split(",")` or `wc -l`) reads the same sequence of tokens as for harmless
placeholders, and each value's token holds exactly that value, decoded. Nobody
writes a grammar: the consumer is a composition of **building blocks** that mirror
the target system or the string operations the code uses, each compared with the
real system or runtime in CI.

Status (design version 2, see `docs/design.md` §14):

- the core (`Nonject/Fmt/`): templates with holes, `join` and terminated lists,
  nested languages, opaque tokens; guards as replacement tables, regular
  validators and guarded alternatives; `SiteSpec.verdict_sound` proves that a
  `proved` verdict means the statement above, and `SiteSpec.sound_of_isProved`
  gives it as a theorem checked by the kernel (`decide +kernel`);
- building blocks (`Nonject/Fmt/Blocks*.lean`): PostgreSQL, MySQL and SQLite, `sh -c`
  command lines, HTML, JSON (`json.loads`, `JSON.parse`), URLs (also nested in
  HTML `href`/`src`; variants for servers that decode `%2F` before they split the
  path or read `;` path parameters), `srcset`, the JavaScript of inline scripts and event
  handlers (nested in HTML), coreutils lines and NUL
  records, Python `split`, `splitlines` and `csv.reader`, Java `split`, PHP
  `explode`, `preg_split` (character classes) and `fgetcsv`, with the encoders of the
  same runtimes and libraries. A block is a pushdown automaton:
  nested comments and JSON nest to any depth;
- `lake exe check`, `lake exe difftest` (encoders, validators, whole sites and consumers),
  `lake exe axiom-audit`, and the case generators for the CI comparisons;
- the agent skill `.claude/skills/verify-injection/`, demos in Python, Java,
  TypeScript and PHP (`examples/`), and integration tests from other Lake projects
  (`tests/consumer/`, `tests/git-consumer/`, a Spring Boot app, a Slim app);
- the version 1 models of SQL, the shell and HTML are test oracles only
  (`NonjectTest/Reference/`): `lake exe reference-compare` checks in CI that the
  building blocks agree with them.

## Build

```sh
lake build --wfail       # builds and runs the tests; warnings (including `sorry`) fail the build
lake exe axiom-audit     # fails if any nonject declaration uses sorry or a non-standard axiom
```

## Using nonject from another project

Add it as a dependency in the project's `lakefile.toml`, with the same
`lean-toolchain` as this repository:

```toml
[[require]]
name = "nonject"
git = "https://github.com/noncat-lang/nonject"
rev = "main"   # better: pin a commit
```

`lake exe check` and `lake exe difftest` then work from that project.
`tests/consumer/` is such a project, with Python, Java and TypeScript code that
builds SQL, Java code that builds HTML with `+` (with a hand-written escaper, and
with the OWASP Java Encoder), a PHP shop (templates, CSV, a shell command), and their
models; `scripts/test-consumer.sh` runs it in CI. `scripts/test-spring.sh` adds a Spring Boot app (`tests/consumer/spring`)
and sends it real requests: the counterexamples inject, the proved sites keep
their structure, and Tomcat reads the paths of the URL block's cases as the block
with `;` path parameters does. `scripts/test-slim.sh` does the same with a PHP app
(`tests/consumer/slim`: Slim, Twig, and SQL for SQLite). All use a path dependency; `scripts/test-git-consumer.sh [REV]`
also checks the real thing: a fresh project that requires nonject by git URL at a
pushed commit (CI passes the commit under test), builds a SQL, a shell and an HTML
site against it, and runs `lake exe check` and `lake exe difftest` there.

## Checking a program's sites

Describe each site, a place where the program builds text from constant parts and
values, as a `Nonject.Fmt.SiteSpec` in a Lean module, build it, and run the checker:

```lean
import Nonject
open Nonject Nonject.Core Nonject.Fmt Nonject.Encoder

/-- `find_user` in db.py: `"... name = '" + name.replace("'", "''") + "'"`. -/
def findUser : Fmt.SiteSpec where
  name := "find_user in db.py"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole (.table (.ofStrings [('\'', "''")])), "'"]

/-- `ls -b DIR | wc -l`: one escaped name per line. -/
def countFiles : Fmt.SiteSpec where
  name := "count files"
  fmt := Blocks.Coreutils.lines.format
  parts := [.terminated "\n" [.hole Blocks.Coreutils.lsB]]
```

```sh
lake build MyModel
lake exe check MyModel          # or: lake exe check --json MyModel
lake exe check --kernel MyModel # the kernel also checks every verdict proved or refuted
```

Each site is reported as `PROVED`, `COUNTEREXAMPLE` (with the value, the text, and
the tokens the consumer sees and expects), `NOT PROVED` (with the reason, for
example a hole in a code position or no contract for a consumer nobody can see),
or `REJECTED` (its proofs use `sorry` or a non-standard axiom). The exit code is 0
only if every site is proved. Examples of every verdict:

```sh
lake exe check Nonject.Examples.Specs Nonject.Examples.ShellSpecs Nonject.Examples.HtmlSpecs \
  Nonject.Examples.JsonSpecs
lake exe check Nonject.Examples.AdHoc   # ls | wc -l, vls, CSV with join/split, no contract
```

The checker computes the verdict by running `SiteSpec.verdict` as compiled code;
`SiteSpec.verdict_sound` is the theorem about that function. With `--kernel` the Lean
kernel evaluates the verdict of every proved site as well, and accepts the theorem
`s.Sound`; for every counterexample it accepts `¬ s.Sound`, from the harmless values and
the values with the attack (`SiteSpec.not_sound_of_refutes`). A verdict the kernel does
not confirm is reported as not proved. The theorems are not saved; the report prints
them, to keep in a module:

```lean
theorem findCustomer_sound : findCustomer.Sound :=
  Fmt.SiteSpec.sound_of_isProved _ (by decide +kernel)

theorem findOrderByRef_insecure : ¬ findOrderByRef.Sound :=
  Fmt.SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "1 OR 1=1".toList .nil)
    (by decide +kernel)
```

This works for every building block (a second or a few for the sites in
`Nonject.Examples.Kernel`); it may need `set_option maxRecDepth 100000`.

A template is a list of parts: constant text, `.hole guard`, `.join sep [...]`
(with `nonEmpty := true` if the program never writes an empty list),
`.terminated sep [...]`, `.nest fmt [...] guard` (a value that is text of another
language) and `.opaque guard "reason"`. Guards: `.table t` (a replacement table;
characters it replaces or drops rather than escapes go in `subst`, with the text they are
read back as: `(c, [])` if dropped), `.regex r` (a
validator), `.branches [...]` (an encoder that chooses the spelling by the value,
such as CSV quoting or `shlex.quote`; a branch's codec `.uescape t` writes the
characters outside ASCII as `\u` escapes, as `json.dumps` does, `.pescape t` as UTF-8
percent escapes, as URL encoders do), `.replace [("\r\n", "\n")] g` (replace texts of
several characters first, then treat the result with `g`), `.raw`. A consumer that matches no
building block is written as a `Fmt.Desc.Desc`, a small state machine with a
stack for nesting; see
`vlsReader` in `Nonject/Examples/AdHoc.lean`. The skill
(`.claude/skills/verify-injection/SKILL.md`) has the catalogue of blocks and
ready-made guards.

## Testing the model against the real code

A specification is only as good as its translation of the code. `lake exe
difftest` runs the real encoder or validator of one hole and its Lean model on
the same inputs (biased towards quotes, backslashes, NUL, non-ASCII text and
non-ASCII digits) and reports every difference:

```sh
lake exe difftest MyModel MyModel.mySite 0 -- python3 adapter.py
```

The adapter is a small program in the target language that calls the real
function. It reads `{"input": "..."}` lines on stdin and answers each with
`{"output": "..."}` (an encoder) or `{"accept": true|false}` (a validator) on
stdout. Besides random inputs it always tries pairs of the characters the guard treats
specially, and `\r\n`: a table cannot describe code that looks at two characters.

A guard may accept more than the code, for example every character outside ASCII for
Python's `\w`: the theorem holds for every value the guard accepts. With `--superset`
such values are counted but are not a mismatch; a value the code accepts and the model
rejects still is.

A guard's test says nothing about the constant text. `--site` compares the whole text,
with an adapter that calls the function that builds it:

```sh
lake exe difftest --site MyModel MyModel.mySite -- python3 adapter.py find_user
```

It reads `{"inputs": ["...", ...]}`, one value per hole (a nested site counts with its own
holes), and answers `{"text": "..."}` or `{"reject": true}`. Sites with `join` or
`terminated` are not supported yet.

A consumer written as a `Desc` is compared with the real reader the same
way (`lake exe difftest --consumer Module Decl -- command`, answers
`{"tokens": [[kind, content], ...]}`). See `tests/difftest/` for adapters, and
`Nonject/Check/DiffTest.lean` for the options (`--count`, `--seed`,
`--max-mismatches`, `--superset`).

## Testing the building blocks against the real systems

The proofs are about the building blocks, so CI compares each with what it models:

- `scripts/test-blocks.sh`: the coreutils, Python, Java, JSON, URL and srcset
  blocks and their encoders against Python (`urllib.parse` for URLs, the HTML
  standard's srcset algorithm), Java, Node (its WHATWG `URL`), `wc -l` and `ls`
  (`lake exe block-cases`);
- `scripts/test-php.sh`: the PHP blocks and guards against PHP (`mysqli` and
  `PDO::quote` with MySQL and PostgreSQL; `--no-databases` skips those). CI runs it with
  PHP 8.3 and the latest stable version;
- `scripts/test-javascript.sh`: the JavaScript block against acorn (needs Node and npm);
- `scripts/test-shells.sh`: the shell block against dash and bash;
- `scripts/test-html.sh`: the HTML block against html5lib (`pip install html5lib`);
- `scripts/test-databases.sh`: the SQL blocks against PostgreSQL, MySQL and SQLite (below);
- `lake exe reference-compare`: the SQL, shell and HTML blocks against the
  version 1 models, on generated texts.

## Testing the SQL blocks against real databases

The SQL blocks must match the database.
`scripts/test-databases.sh` generates queries with `lake exe db-cases`, lets the
block predict each result (a string literal's content, a number, the same result for
`= -5` as for `= (-5)`, or `1` after a comment), and checks that PostgreSQL, MySQL
and SQLite (Python's `sqlite3`) return exactly that. CI runs it
against PostgreSQL 17 and MySQL 8.4. Locally, for example:

```sh
docker run -d -e POSTGRES_PASSWORD=pw -p 5432:5432 postgres:17
docker run -d -e MYSQL_ROOT_PASSWORD=pw -p 3306:3306 mysql:8.4
pip install "psycopg[binary]" pymysql
PGHOST=127.0.0.1 PGUSER=postgres PGPASSWORD=pw MYSQL_PASSWORD=pw scripts/test-databases.sh
```

The block may reject queries the database accepts (it fails closed); those are
counted, not compared.

Lean version: see `lean-toolchain`. No dependencies beyond Lean itself: no
Mathlib, no Batteries. Random inputs for the differential test come from a small
generator of our own (`Nonject/DiffTest.lean`).
