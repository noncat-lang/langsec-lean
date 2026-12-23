# Static sink checks: can only proved builders reach a sink?

Research for issue #40, as of 2026-12-23. Every claim links to a primary source. **(I)** marks our own
inference. Nothing here picks a language, a tool or a sink.

## Short answer

No tool examined guarantees this on its own, in any of the four languages. The sources support a combination:
**(1)** a wrapper around the sink accepts only an opaque type; **(2)** raw sinks are forbidden outside the wrapper;
**(3)** ways to forge the type (casts, reflection, deserialisation, ignore comments) are forbidden or listed.

Check 1 is an allow-list. Check 2 is always a **list of known sinks**: a sink nobody listed is not reported. So the claim
can only be "no other text reaches a *listed* sink, in the *analysed* code".

- **Java** has the strongest static base: nominal types, modules, bytecode checks that can include dependencies, and the
  only checker whose manual states a guarantee (with exceptions).
- **PHP** enforces the wrapper's parameter type at run time, but any code can forge the object.
- **JavaScript/TypeScript** has unsound, erased types, but browsers enforce Trusted Types at DOM sinks, for dependencies
  too.
- **Python** has no private constructor and no run-time type enforcement; mypy does not implement `LiteralString`.

Taint tools (Psalm, CodeQL, Semgrep, Pysa) search for flows: a second net, not the guarantee.

## General distinctions

**Allow-list or flow search.** An allow-list asks "is this argument of type X?" and needs no knowledge of sources. A flow
search asks "does a known source reach a known sink?" and is silent when it loses the path. Psalm says it ["can only
report paths it knows about"][psalm-taint]; CodeQL lists library code without source, and call targets known only at run
time, as [challenges to an accurate and complete graph][codeql-df].

**Literal strings are not the type for our sinks.** `literal-string` and `LiteralString` mean "written by the developer".
A builder's output contains run-time values, so it is not literal: PEP 675 infers [`str` for a format string that uses a
`str` variable][pep675]. The type fits the *constant part* given to a builder, or a query whose values are all bound
parameters, not the finished text **(I)**.

**What the opaque type must say (I).**

- "Made by a builder" is weaker than "made by a builder with a proved `SiteSpec`". The link from type to verdict must
  come from elsewhere (#42), for example by generating constructors only for proved sites.
- The type must name its consumer. Google uses [separate types per context][shtypes] (`SafeHtml`, `SafeUrl`, ...); for
  nonject that means one per consumer model, since text proved for PostgreSQL is not proved for MySQL.
- It must not offer concatenation. Google's Go type [does][safesql], because its contract is "only constants". Statement (R)
  is about one whole text, so two proved texts joined are a new, unproved site.

### What each mechanism claims

| Mechanism | Kind | Claim in its own documentation | Sinks known out of the box |
|---|---|---|---|
| Google safe types + ban on raw APIs | allow-list | Go `safesql` ["guarantees"][safesql] constants only, *if* unchecked and legacy conversions are not used and the raw `sql` package is forbidden | those the library wraps |
| Checker Framework, Tainting Checker | allow-list (`@Untainted`) | [a guarantee][cf], if every part of the program is checked and no warning is left; "by default, unsound in a few places" | ["not useful unless you annotate"][cf-taint] sources and sinks |
| Error Prone `@CompileTimeConstant`, `@RestrictedApi` | allow-list; call ban | compile-time error; no soundness claim found | [annotated APIs only][ep-restr-src] |
| ArchUnit, forbidden-apis | call ban on bytecode | none found | none / signatures you list |
| Trusted Types (browser) | allow-list, **run time** | does [not protect against malicious authors][tt] of the page's own code | DOM XSS sinks, `eval` |
| tsec, safety-web | allow-list at DOM sinks | ["most of the Trusted Types sinks"][tsec]; safety-web is ["not ready for production yet"][sweb] | [21 DOM and script rules][tsec-checks], no SQL, no Node.js shell |
| TypeScript types | allow-list | a sound type system is an explicit [non-goal][ts-goals] | none |
| PHPStan `disallowed-calls` | call ban | ["doesn't aim to detect-all-the-things"][spaze] | bundled list for [execution functions][spaze-bundled] |
| Psalm taint analysis | flow search | reports known paths only | [broad][psalm-taint]: SQL, shell, HTML, `eval`, ... |
| CodeQL | flow search | see above; [PHP is not supported][codeql-langs] | broad, extensible with [`sinkModel`][codeql-model] |
| Semgrep | pattern and flow search | the free edition [stops at file boundaries, an "explicit tradeoff"][semgrep-phil]; cross-file is [paid and only for some languages][semgrep-taint] | whatever the rules list |
| Pysa | flow search | documents settings that cause [false negatives][pysa-adv] | [many models included][pysa-basics] |

**Maintenance (releases read from the package registries on 2026-12-23).** Active in the last four months: Error Prone 2.54.0,
Checker Framework [4.5.0][cf-mvn], ArchUnit 1.5.1, forbidden-apis 3.11, Psalm 7.49.0, PHPStan 2.4.1,
phpstan-disallowed-calls 4.15.1, mypy 2.5.0, Pyright 1.1.414, Pyrefly 1.5.3, Semgrep 1.190.0, tsec 0.2.10,
typescript-eslint 8.77.0, and CodeQL [2.27.7][codeql-cl]. Slower or changed: `safevalues` 1.2.0
([February 2025][sv-npm]); safety-web still [alpha][sweb-npm] (January 2026); Java `safe-html-types` 1.0.8
([November 2017][sht-mvn]). Pyre is [archived][pyre]; Pysa moved to [its own repository][pysa-new] and now uses Pyrefly's
types.

## PHP

| Part of the strongest combination **(I)** | Source |
|---|---|
| A `final` class with a private constructor as the wrapper's *native* parameter type. A wrong type raises a `TypeError` at run time, even in code that no tool analysed | [PHP manual][php-types] |
| Ban raw functions, methods and constructors (`exec` and backticks, `PDO::query`, `new PDO`), `echo`, `print` and `eval`, allowed only in the wrapper's path, class or attribute | [disallowed-calls][spaze-custom] |
| The same as an own rule: restricted-usage extensions also see first-class callables such as `$pdo->query(...)` | [PHPStan][phpstan-restr] |
| Ban `$obj->$method()` with `noVariableVariables`; level 9 or 10 for `mixed` | [strict rules][phpstan-strict], [levels][phpstan-levels] |
| Psalm taint analysis as a second net | [Psalm][psalm-taint] |

`literal-string` exists in [Psalm][psalm-types] and [PHPStan][phpstan-types]. The `is_literal()` RFC, which would have
given PHP the same check at run time, was [declined][is-literal].

**Remaining holes**

- *Forging the type:* [`Closure::bind`][php-bind] gives a closure access to private members,
  [`newInstanceWithoutConstructor`][php-nowctor] skips the constructor, [reflection writes private
  properties][php-refl] without `setAccessible` since PHP 8.1, and [`unserialize`][php-unser] creates objects. All can be
  put on the ban list; none is blocked by the language **(I)**.
- *Lying to the tool:* PHPStan ["always trusts"][phpstan-var] an inline `@var`, and `@phpstan-ignore` hides an error. The native type
  still holds at run time.
- *Dynamic calls:* the maintainers of disallowed-calls say it is not a defence against hostile developers, who
  ["can obfuscate the calls"][spaze].
- *Dependencies:* `vendor/` is covered only if analysed. disallowed-calls can be run alone to [check third-party
  code][spaze]; Psalm wants [annotations][psalm-taint] for flows through vendor code, interfaces and stubs.
- *Templates:* Psalm's Twig support is a plugin feature marked [experimental][psalm-twig]. Twig's [`raw`][twig] filter
  switches escaping off.

## Java

| Part of the strongest combination **(I)** | Source |
|---|---|
| A `final` class with a private constructor, in a named module that does not open its package. `setAccessible` then [cannot enable access][java-acc] from another module | Java API |
| Only the wrapper's module `requires java.sql`. Compiled code in a *named* module that does not read it [cannot access it][jep261] | JEP 261 |
| Ban raw sinks, `java.lang.reflect`, deserialisation and `Unsafe` on **bytecode**. ArchUnit can [import JAR files][archunit], so dependencies can be included; [forbidden-apis][forbidden] does the same kind of check | ArchUnit |
| `@RestrictedApi` on own unsafe methods. It also reports method references and [overrides of a restricted method][ep-restr-src] | Error Prone |
| `@Untainted` on the raw sinks through stub files, where text must stay a `String` | [Checker Framework][cf-taint] |

`@CompileTimeConstant` accepts [only constant expressions, and rejects method references and lambdas][ep-ctc] it could not
follow. Like `LiteralString`, it fits the constant part of a site.

**Remaining holes**

- *Reflection:* the reflection API [assumes the caller reads the target's module][sotms], so `java.sql` stays reachable by
  `Class.forName`. The Checker Framework's [conservative annotations for `Method.invoke`][cf-refl] report such calls.
- *Class path:* the unnamed module [reads every other module][sotms], and `setAccessible` [always succeeds][java-acc] on
  its packages. The module argument fails for an application that does not run on the module path.
- *Dependencies* with their own `requires java.sql` (an ORM) reach the driver legally **(I)**.
- *Shell:* `Runtime.exec` is in [`java.base`][java-runtime], which every module reads. It needs the call ban.
- *Suppression:* `@SuppressWarnings("RestrictedApi")` [switches the check off][ep-restr], past the reviewed allow-list;
  Checker Framework suppressions [void its guarantee][cf].
- *Unchecked code:* the Checker Framework trusts annotations of libraries, native methods and [generated bytecode][cf].
  JSP pages are compiled separately, so they need their own check or a ban **(I)**.
- *Deserialisation* ["sidesteps the field access control mechanisms"][java-sec]. *Native code* can be denied with
  [`--illegal-native-access=deny`][jep472]. Changing `final` fields by reflection [only warns][jep500] since JDK 26.

## JavaScript and TypeScript

| Part of the strongest combination **(I)** | Source |
|---|---|
| A class with a private member: such classes are [compared by origin][ts-compat], not by shape. Use `#private`, which is [private at run time too][ts-classes]; a wrapper can test for it, because TypeScript types are erased | TypeScript |
| Lint: [`no-unsafe-argument`][te-arg] stops `any`, [`no-unsafe-type-assertion`][te-assert] stops narrowing casts, plus `no-explicit-any` and `ban-ts-comment` | typescript-eslint |
| [`--no-inline-config`][eslint-cli], so that comments cannot switch rules off | ESLint |
| Ban imports of `child_process` and drivers outside the wrapper | [ESLint][eslint-imports] |
| **Browser:** `require-trusted-types-for 'script'`, and `trusted-types` listing only the builder's policy. Strings are then rejected at run time, `createPolicy` [throws for other names][mdn-tt-csp], and the code of dependencies ["can be excluded from the review"][tt] unless it creates a policy | W3C, MDN |
| tsec or safety-web to find violations at build time | [tsec][tsec] |

Trusted Types are in Chrome 83, Safari 26 and [Firefox 148][bcd]. The API is ["not opinionated"][safevalues] about what is
safe: it proves "came through this policy", nothing more. React's `dangerouslySetInnerHTML` [accepts
`TrustedHTML`][react].

Branded types (`string & {brand}`) are weaker than a class: a single `as` creates one **(I)**, because TypeScript allows
[assertions to a more specific type][ts-assert]. Template literal types describe the shape of a string, not where it came
from **(I)**.

**Remaining holes**

- *Casts:* assertions are [removed by the compiler][ts-assert], with no run-time check. TypeScript's `private` is [open to
  bracket access][ts-classes].
- *Dynamic import:* `no-restricted-imports` covers [static imports only][eslint-imports].
- *Node.js sinks* (SQL drivers, `child_process`) have no counterpart to Trusted Types. Node's permission model can deny
  child processes, but for the whole process, and it is a ["seat belt"][node-perm], not a defence against malicious code.
- *Trusted Types gaps:* [documents without the same policy, script gadgets, browser extensions][tt].
- *Tool versions:* TypeScript 7.0 shipped [without a compiler API][ts7]; 7.1 has a [new one][ts71]. typescript-eslint
  supports [`<6.1.0`][te-vers] and tsec [`<7.0.0`][tsec-npm], so the typed rules need TypeScript 6 next to 7 today.

## Python

| Part of the strongest combination **(I)** | Source |
|---|---|
| A class (not a `NewType`) that the wrapper checks with `isinstance`, because Python [does not enforce annotations][py-typing] | Python docs |
| Pyright in strict mode, plus `reportAny` and `reportExplicitAny` | [Pyright][pyright] |
| Ban drivers, `subprocess`, `os.system`, `pickle` and `ctypes` outside the wrapper, with Ruff's [`banned-api`][ruff] (imports and accesses) or Import Linter's [`forbidden` contract][implint] | Ruff, Import Linter |
| `LiteralString` for constant parts | [PEP 675][pep675] |
| Pysa or CodeQL as a second net | see above |

`LiteralString` depends on the checker. The typing conformance suite lists it as [not implemented in mypy][conf-mypy]
(tested with 2.4.0) and passed by [Pyright][conf-pyright] and [Pyrefly][conf-pyrefly]; mypy's source still [maps it to
`str`][mypy-nodes]. Under mypy, any `str` passes.

The driver psycopg 3 is typed this way, but also accepts [`bytes` and template strings][psycopg-abc]; `sqlite3` takes
[plain `str`][ts-sqlite].

**Remaining holes**

- *Forging the type:* private members ["don't exist in Python"][py-private]. PEP 675 rejects `NewType("SafeSQL", str)`
  because anyone can call it, and cites a [Django CVE][pep675]. `pickle` [does not call `__init__`][pickle] by default.
- *Lying to the tool:* PEP 675 itself lists [missing annotations, `cast`, `Any`, `# type: ignore`][pep675] and a function that
  rebuilds a string from literals. It protects against mistakes, not against malicious developers.
- *Ignore comments:* Pyright can disable `# type: ignore`, but the setting [does not affect `# pyright: ignore`][pyright].
- *Dynamic access* (`getattr`, `importlib`, `eval`, monkeypatching): we found no static tool that claims to cover it.
- *Dependencies:* type checking the application does not show whether a library reaches the driver itself **(I)**.

## Exceptions: declaring and reviewing them

Google's practice is documented best:

- **Three separate doors.** [Unchecked conversions][unchecked] promise that the contract holds and are reviewed once. Legacy
  conversions mark code that is still a risk. Test-only conversions live in a separate target.
- **Access is allow-listed**, by build visibility; new call sites need [approval first][unchecked].
- **Generated code** by a reviewed generator gets [its own conversion function][unchecked]. This is close to #42's W1 and W2.
- **Reason in the code.** `safevalues` requires a [`justification`][sv-reviewed] (checked outside production);
  `@RestrictedApi` shows an annotation with [`reviewer` and `comments`][ep-restr-ann], plus a "legacy" one that only warns.
- **Cost.** One rotating engineer, part-time, handles reviews for [hundreds to thousands of developers][sre12].

| Tool | Record of exceptions | Weakness |
|---|---|---|
| Error Prone | annotation, or [`allowedPaths`][ep-restr-ann] | `@SuppressWarnings` goes past both |
| ArchUnit | [frozen violations][archunit] in a versioned file, which can be locked in CI | regular-expression ignore file |
| Checker Framework | `@SuppressWarnings`; [`-AwarnUnneededSuppressions`][cf-supp] | the reason is only a convention |
| tsec | [JSON list][tsec] per rule | whole files, not call sites |
| ESLint | comment with [optional description][eslint-conf] | must be forbidden separately |
| PHPStan | `@phpstan-ignore id (reason)`; [`reportIgnoresWithoutComments`][phpstan-cfg] makes the reason mandatory; unused ignores [are reported][phpstan-ign] | off by default; inline `@var` leaves no trace |
| Semgrep | `nosemgrep`; the finding is [kept as "Ignored"][semgrep-ign] | |

Approval can be enforced by keeping exceptions in one file with a [required code owner][codeowners].

## Consequences for completeness

1. **The sink list is an assumption.** The report should name it with a version, and say which code was analysed
   (application, dependencies, templates).
2. **The trusted base grows** by the wrapper, the module that can create the opaque type, the analyser and its
   configuration.
3. **Suppressions belong in the report:** none, or each with reason and approver. The tools' own records differ too
   much, so a separate search for suppression comments is needed **(I)**.
4. **A check at the sink (W4) closes only some holes (I).** It catches forged or miscast values, because it examines
   the text itself. It does not see code that calls the raw driver. So W4 can replace check 3, but not check 2.
5. **Dependencies:** only bytecode bans on JARs and Trusted Types were found to cover them as they ship. Elsewhere they
   are scanned as source, or are an explicit assumption.
6. **Templates outside the language** need their own check or a ban.
7. **Hostile developers are out of reach.** PEP 675, Trusted Types, disallowed-calls and Node's permission model all say
   so for themselves. The claim should be about mistakes, not sabotage.

## Not established

- Whether any combination has been *proved* sound. We found none; the Checker Framework's guarantee is stated in its
  manual with the exceptions above.
- Nothing was run. The combinations are assembled from documentation; no prototype shows that the parts work together.
- Whether tsec and safety-web report a sink reached through a receiver of type `any`.
- Whether ArchUnit, forbidden-apis, Import Linter or Ruff document reflection or dynamic imports as a limit; the pages
  read do not mention it. The forbidden-apis wiki could not be fetched.
- JSP and JSX: no tool documentation read promises complete coverage of either.
- Frameworks and ORMs with raw-SQL methods. Each would add entries to the sink list.

[archunit]: https://www.archunit.org/userguide/html/000_Index.html
[bcd]: https://raw.githubusercontent.com/mdn/browser-compat-data/main/http/headers/Content-Security-Policy.json
[cf]: https://checkerframework.org/manual/#checker-guarantees
[cf-mvn]: https://repo1.maven.org/maven2/org/checkerframework/checker-qual/maven-metadata.xml
[cf-refl]: https://checkerframework.org/manual/#reflection-resolution
[cf-supp]: https://checkerframework.org/manual/#suppressing-warnings
[cf-taint]: https://checkerframework.org/manual/#tainting-checker
[codeowners]: https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners
[codeql-cl]: https://raw.githubusercontent.com/github/codeql-cli-binaries/main/CHANGELOG.md
[codeql-df]: https://codeql.github.com/docs/writing-codeql-queries/about-data-flow-analysis/
[codeql-langs]: https://docs.github.com/en/code-security/code-scanning/introduction-to-code-scanning/about-code-scanning-with-codeql
[codeql-model]: https://codeql.github.com/docs/codeql-language-guides/customizing-library-models-for-java-and-kotlin/
[conf-mypy]: https://raw.githubusercontent.com/python/typing/main/conformance/results/mypy/literals_literalstring.toml
[conf-pyrefly]: https://raw.githubusercontent.com/python/typing/main/conformance/results/pyrefly/literals_literalstring.toml
[conf-pyright]: https://raw.githubusercontent.com/python/typing/main/conformance/results/pyright/literals_literalstring.toml
[ep-ctc]: https://errorprone.info/bugpattern/CompileTimeConstant
[ep-restr]: https://errorprone.info/bugpattern/RestrictedApi
[ep-restr-ann]: https://raw.githubusercontent.com/google/error-prone/master/annotations/src/main/java/com/google/errorprone/annotations/RestrictedApi.java
[ep-restr-src]: https://raw.githubusercontent.com/google/error-prone/master/core/src/main/java/com/google/errorprone/bugpatterns/RestrictedApiChecker.java
[eslint-cli]: https://raw.githubusercontent.com/eslint/eslint/main/docs/src/use/command-line-interface.md
[eslint-conf]: https://raw.githubusercontent.com/eslint/eslint/main/docs/src/use/configure/rules.md
[eslint-imports]: https://raw.githubusercontent.com/eslint/eslint/main/docs/src/rules/no-restricted-imports.md
[forbidden]: https://raw.githubusercontent.com/policeman-tools/forbidden-apis/main/README.md
[implint]: https://import-linter.readthedocs.io/en/stable/contract_types/
[is-literal]: https://wiki.php.net/rfc/is_literal
[java-acc]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/reflect/AccessibleObject.html
[java-runtime]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/Runtime.html
[java-sec]: https://www.oracle.com/java/technologies/javase/seccodeguide.html
[jep261]: https://openjdk.org/jeps/261
[jep472]: https://openjdk.org/jeps/472
[jep500]: https://openjdk.org/jeps/500
[mdn-tt-csp]: https://raw.githubusercontent.com/mdn/content/main/files/en-us/web/http/reference/headers/content-security-policy/trusted-types/index.md
[mypy-nodes]: https://raw.githubusercontent.com/python/mypy/master/mypy/nodes.py
[node-perm]: https://nodejs.org/api/permissions.html
[pep675]: https://raw.githubusercontent.com/python/peps/main/peps/pep-0675.rst
[php-bind]: https://www.php.net/manual/en/closure.bind.php
[php-nowctor]: https://www.php.net/manual/en/reflectionclass.newinstancewithoutconstructor.php
[php-refl]: https://www.php.net/manual/en/reflectionproperty.setvalue.php
[php-types]: https://www.php.net/manual/en/language.types.declarations.php
[php-unser]: https://www.php.net/manual/en/function.unserialize.php
[phpstan-cfg]: https://raw.githubusercontent.com/phpstan/phpstan/2.4.x/website/src/config-reference.md
[phpstan-ign]: https://raw.githubusercontent.com/phpstan/phpstan/2.4.x/website/src/user-guide/ignoring-errors.md
[phpstan-levels]: https://raw.githubusercontent.com/phpstan/phpstan/2.4.x/website/src/user-guide/rule-levels.md
[phpstan-restr]: https://raw.githubusercontent.com/phpstan/phpstan/2.1.x/website/src/developing-extensions/restricted-usage-extensions.md
[phpstan-strict]: https://raw.githubusercontent.com/phpstan/phpstan-strict-rules/2.1.x/README.md
[phpstan-types]: https://raw.githubusercontent.com/phpstan/phpstan/2.4.x/website/src/writing-php-code/phpdoc-types.md
[phpstan-var]: https://raw.githubusercontent.com/phpstan/phpstan/2.4.x/website/src/writing-php-code/phpdocs-basics.md
[pickle]: https://docs.python.org/3/library/pickle.html
[psalm-taint]: https://raw.githubusercontent.com/vimeo/psalm/master/docs/security_analysis/index.md
[psalm-twig]: https://raw.githubusercontent.com/psalm/psalm-plugin-symfony/master/README.md
[psalm-types]: https://raw.githubusercontent.com/vimeo/psalm/master/docs/annotating_code/type_syntax/scalar_types.md
[psycopg-abc]: https://raw.githubusercontent.com/psycopg/psycopg/master/psycopg/psycopg/abc.py
[py-private]: https://docs.python.org/3/tutorial/classes.html#private-variables
[py-typing]: https://docs.python.org/3/library/typing.html
[pyre]: https://raw.githubusercontent.com/facebook/pyre-check/main/README.md
[pyright]: https://raw.githubusercontent.com/microsoft/pyright/main/docs/configuration.md
[pysa-adv]: https://raw.githubusercontent.com/facebook/Pysa/main/documentation/website/docs/pysa_advanced.md
[pysa-basics]: https://raw.githubusercontent.com/facebook/Pysa/main/documentation/website/docs/pysa_basics.md
[pysa-new]: https://raw.githubusercontent.com/facebook/Pysa/main/README.md
[react]: https://raw.githubusercontent.com/reactjs/react.dev/main/src/content/reference/react-dom/components/common.md
[ruff]: https://docs.astral.sh/ruff/rules/banned-api/
[safesql]: https://raw.githubusercontent.com/google/go-safeweb/master/safesql/safesql.go
[safevalues]: https://raw.githubusercontent.com/google/safevalues/main/README.md
[semgrep-ign]: https://semgrep.dev/docs/ignoring-files-folders-code
[semgrep-phil]: https://semgrep.dev/docs/contributing/semgrep-philosophy
[semgrep-taint]: https://semgrep.dev/docs/writing-rules/data-flow/taint-mode/overview
[sht-mvn]: https://repo1.maven.org/maven2/com/google/common/html/types/types/maven-metadata.xml
[shtypes]: https://raw.githubusercontent.com/google/safe-html-types/main/doc/safehtml-types.md
[sotms]: https://openjdk.org/projects/jigsaw/spec/sotms/
[spaze]: https://raw.githubusercontent.com/spaze/phpstan-disallowed-calls/main/README.md
[spaze-bundled]: https://raw.githubusercontent.com/spaze/phpstan-disallowed-calls/main/docs/configuration-bundled.md
[spaze-custom]: https://raw.githubusercontent.com/spaze/phpstan-disallowed-calls/main/docs/custom-rules.md
[sre12]: https://google.github.io/building-secure-and-reliable-systems/raw/ch12.html
[sv-npm]: https://registry.npmjs.org/safevalues
[sv-reviewed]: https://raw.githubusercontent.com/google/safevalues/main/src/restricted/reviewed.ts
[sweb]: https://raw.githubusercontent.com/google/safety-web/main/README.md
[sweb-npm]: https://registry.npmjs.org/@safety-web/eslint-plugin
[te-arg]: https://typescript-eslint.io/rules/no-unsafe-argument/
[te-assert]: https://typescript-eslint.io/rules/no-unsafe-type-assertion/
[te-vers]: https://typescript-eslint.io/users/dependency-versions/
[ts-assert]: https://www.typescriptlang.org/docs/handbook/2/everyday-types.html#type-assertions
[ts-classes]: https://www.typescriptlang.org/docs/handbook/2/classes.html#caveats
[ts-compat]: https://www.typescriptlang.org/docs/handbook/type-compatibility.html
[ts-goals]: https://raw.githubusercontent.com/wiki/microsoft/TypeScript/TypeScript-Design-Goals.md
[ts-sqlite]: https://raw.githubusercontent.com/python/typeshed/main/stdlib/sqlite3/__init__.pyi
[ts7]: https://devblogs.microsoft.com/typescript/announcing-typescript-7-0/
[ts71]: https://devblogs.microsoft.com/typescript/announcing-typescript-7-1/
[tsec]: https://raw.githubusercontent.com/google/tsec/main/README.md
[tsec-checks]: https://raw.githubusercontent.com/google/tsec/main/docs/supported-checks.md
[tsec-npm]: https://registry.npmjs.org/tsec/latest
[tt]: https://www.w3.org/TR/trusted-types/
[twig]: https://twig.symfony.com/doc/3.x/filters/raw.html
[unchecked]: https://raw.githubusercontent.com/google/safe-html-types/main/doc/safehtml-unchecked.md
