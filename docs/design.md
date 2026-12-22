# nonject: design

Status: version 2. Version 1 covered SQL, shell commands and HTML with one
hand-written lexer model each. Version 2 extends the approach to **any output
language**, including ad hoc formats that a developer never wrote a grammar for
(`ls | wc -l`, a CSV-like line built with `+` and read back with `split`). The
decisions below were agreed in a design review; §14 lists the implementation
status and the known limits.

## 1. Goal

`nonject` is a Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used **only as the proof language**. The software
being checked can be written in any language (Java, TypeScript, Python, PHP, ...).

Two use cases:

1. **Check existing software**: model its injection-relevant parts in Lean,
   then either prove them safe or find a concrete attack string.
2. **Build new software with an agent**: the agent writes the code and its
   Lean model, and must get a proof before the code counts as safe.

A *site* is a place where a program builds text from constant parts and values:
a SQL query, a command line, an HTML page, a line of a log file, a record of a
CSV file. The text is read by a *consumer*: a database, a shell, a browser, or
other code of the same or another program (`line.split(",")`, `wc -l`). The
consumer defines the output language, whether or not anyone wrote it down.

## 2. Security property

### 2.1 The main statement (R): the parse tree does not depend on the values

For every value the guards let through, the consumer's **parse tree with
decoded leaves** is the same as for harmless placeholder values, except that
the leaf of each hole holds the value instead of the placeholder:

```
parse (render vals) = parse (render placeholders) [placeholders ↦ vals]
```

* *Parse tree*: the tree the consumer's parser builds, or the token sequence
  for formats that have no syntax above the tokens (most ad hoc formats).
* *Decoded leaves*: a leaf holds a token's content after the lexical decoding
  the language defines: escapes, the choice of quotes, HTML character
  references, the shell's quote removal. `'it''s'` and `E'it\'s'` are the same
  leaf. This is how *lexical sugar* is resolved (§2.3).
* *Token kinds* are what the real lexer hands to its parser: PostgreSQL's
  scanner returns the same kind for `'...'`, `E'...'` and `$$...$$`; a CSV
  field is a field with or without quotes; a shell word counts after quote
  removal. For every building block (§4) this is established from the
  implementation or its specification and tested in CI (§9).
* *Placeholders*: harmless values, distinct from each other, that the guards
  accept. The expected tree is therefore computed, never written by hand: an
  agent cannot make the statement tautological.

The statement is static and about **all** values, not a run-time check of one
text.

### 2.2 Why the parse tree and not the AST

What matters in the end is the AST the consumer works with. But the AST cannot
be inferred reliably: from the producer's code not at all, from the consumer's
code only up to an arbitrary cut (is `int(" 7")` the same as `"+7"`?), and for
databases, shells and browsers there is no code to read it from.

It is not needed either: every deterministic parser builds its AST as a
**function of the parse tree**. If the parse trees are equal for all values, the
ASTs are equal too, for *every* AST the real system builds from them. Equality
of the ASTs is the goal; equality of the parse trees is the sufficient condition
that nonject proves.

### 2.3 Sugar

* **Lexical sugar** (escapes, quote styles, entities) is resolved by decoding
  the leaves. Therefore an encoder that writes `a` for one value and `"a,b"`
  for another (CSV with minimal quoting, `shlex.quote`) can be proved: both are
  one field with the value as content (§6.2).
* **Syntactic sugar** is not resolved: PostgreSQL's `'a'` newline `'b'` (one
  literal), `x IN (1)` against `x = 1`, optional end tags in HTML. When a value
  can produce such a different tree with possibly the same AST, the verdict is
  *not proved*, with the note "parse tree differs, AST possibly equal". The
  method is incomplete there, never unsound.

### 2.4 The encoder statement (E)

The second public statement is about one guard in one context, independent of
any site: *this table (validator, encoder) is safe in context X of language L*.
For every value, writing it in context X keeps the consumer inside the token,
leaves the stack unchanged, and adds exactly the value (or its declared lossy
replacement, §6.1) to the token's content:

```
EncOkAs s0 enc v w :=  ∀ T f acc, ∃ e ∈ ends s0,
  run ⟨T, toMode s0 f acc⟩ (enc v) = ok ⟨T, toMode e f (w.reverse ++ acc)⟩
```

This is what a paved-road library of escapers ships ("this escaper is safe for
CSV fields"), the counterpart of `codec_ok` in `lib-security-property`
(`HANDOFF-langsec-lib-security-property.md`). (R) for a site follows from (E)
for its guards and the analysis of the template (§5).

### 2.5 What is not proved

The statement is about the consumer's parse tree. It says nothing about what
the consumer does with the content of a data leaf:

* HTML: attribute values that are code again by their name (`onclick`,
  `style`, `href`/`src` with an open scheme), unless the inner language is
  declared and checked (§5.3); foster parenting in the tree builder.
* Shell: whether a program runs an argument as code (`sh -c`, `eval`,
  `find -exec`) or reads it as an option (`-rf`).
* SQL: `%` and `_` stay wildcards in `LIKE`; dynamic SQL evaluates content again.
* Normalisations after parsing (`strip`, `lower`, `int`, §4.3).

### 2.6 Compared with the literature

* Su and Wassermann (POPL 2006) define injection on the parse tree: the input
  must form one complete subtree. nonject's statement is of this kind, with the
  tree of the consumer and without needing its full grammar (§2.2).
* Ray and Ligatti (2012) define it lexically: input may end up in value tokens
  only. nonject is stricter: the whole tree is fixed and each value stays in
  *its one* leaf.
* Hermerschmidt, Kugelmann and Rumpe (SPW 2015) require `parse(unparse(x)) = x`
  for every AST `x`. (R) is this round trip for the AST the template and its
  holes describe, with the parse tree in place of the AST (§2.2).

## 3. Scope

* **Deterministic context-free output languages.** Everything a consumer reads
  character by character with a stack (LL and LR languages) is covered.
  Ambiguous grammars are rejected: two trees for one text are an injection
  risk in themselves. Constructs beyond context-free languages are reported as
  *not supported*: length prefixes (`5:hello`), here-documents, PostgreSQL's
  `$tag$...$tag$`, parsers with backreferences. The version 1 models already
  failed closed on the last three.
* **Characters, not bytes.** Text is a sequence of Unicode scalar values.
  Byte-level attacks, invalid UTF-8 and lone surrogates are out of scope and in
  the trusted base (§10). Consumers that treat other characters as structure
  (Python's `splitlines` splits at eleven different characters) are modelled as
  such.
* **Prompt injection** is out of scope (no formal language).
* **PHP is a language of the checked program**, like Python and Java: its escapers are
  guards, its readers are blocks. Two things are not goals: a front end that reads PHP
  (or any other) source code and writes the model, and PHP code as the text a program
  builds (code generators, `eval`).

## 4. The consumer model

### 4.1 No grammar from the user

Nobody has to specify the output language. The consumer's code *is* its
definition, and an agent models it the way it already models encoders:

* **Target systems** (PostgreSQL, MySQL, SQLite, `sh -c`, HTML) are building blocks of
  the library.
* **Consumer code** is translated into a composition of **building blocks**
  that mirror the string operations it uses: `lines`, `split(",")`,
  `csv.reader`, `wc -l`, ...
* A **hand-written parser** (a loop over characters, a regular expression) that
  matches no building block is translated into the internal representation
  (§8). If it is not deterministic context-free, the verdict is *not
  supported*.

The differential test (§9) compares every model with the real code.

### 4.2 The catalogue of string operations

Every string operation of a supported runtime gets a role, which decides where
it ends up in the model:

| Role | Examples | Becomes |
|---|---|---|
| structural (consumer) | `split`, `rsplit`, `splitlines`, `partition`, `find`/`index` with slicing, reading lines, regex split and groups, `csv`, `json`, `shlex` | a building block of the consumer's automaton |
| decoding (consumer) | `replace` that undoes an escape, `unquote`, `unescape` | part of the leaf decoding |
| normalising (consumer) | `strip`, `lower`, `upper`, `int`, `float`, `removeprefix` | not modelled after the cut (§4.3), reported as information |
| checking | `startswith`, `in`, `==`, `len`, `isdigit`, `re.fullmatch` | a validator (§6.3) |
| producing (producer) | `+`, `format`, f-strings, `%`, `join`, `replace` as escaper, `*`, padding, `StringBuilder` | the template (§5) and its encoders (§6) |

The semantics of an operation differ between runtimes (`"a,,".split(",")` is
`["a", "", ""]` in Python and `["a"]` in Java, which drops trailing empty
strings), so building blocks are named per runtime (`Py`, `Java`, `Js`,
`Coreutils`, `Php`) and compared with the real runtime in CI (§9). The catalogue
starts with these five runtimes and grows by how often an operation occurs. An
operation that is not in the catalogue gives the verdict *not supported*.

### 4.3 Where the consumer model ends

* The leaves include the **decoding**, the inverse of the producer's encoder
  (`replace("%2C", ",")`, `unquote`).
* They do not include **normalisations** (`strip`, `lower`, `int`). Those
  happen after parsing and cannot change the structure. The report lists them
  as information.
* Exception: a normalisation *before* a structural operation
  (`line.strip().split(",")`) is part of the automaton.

### 4.4 Static inference: future work

Schröder and Cito infer the input language of Python ad hoc parsers statically
(Panini, OOPSLA 2025; ICSE-NIER 2022). Their axioms for string operations are
the same kind of catalogue as §4.2. Panini infers only the *set of accepted
inputs*, not which substring becomes which field, only regular languages, and
only for Python. nonject therefore lets the agent translate and tests the
translation; static inference of the structure is future work.

## 5. Templates

### 5.1 Constant text, holes, one hole per token

A template is constant text with holes. The guard of a hole does not say where
the hole is: the analysis runs the consumer's automaton over the constant text
and computes the context of each hole. A hole must be inside a data token (a
string literal, a field, an argument word, a text node), constant text may come
before and after the value in that token, and the token must end before the
next hole. Any other position is a finding.

### 5.2 Repetition

`join` and loops build lists of unknown length. A template may contain a
**repetition** of a sub-template (several holes, nested repetitions), in two
forms:

* `join sep body`: `body₁ sep body₂ sep ... bodyₙ` (`",".join(fields)`);
* `terminated sep body`: `body₁ sep ... bodyₙ sep` (one line plus `\n` per file,
  as `ls` writes it).

The analysis requires a fixpoint: the consumer's state after `body sep` is the
state before `body`. Then (R) holds for every number of repetitions. An empty
list must be distinguishable from every non-empty one. For `join` with a body
that can be empty, `[]` and `[""]` give the same text, so the analysis reports
this as a finding unless the specification declares the list non-empty (a
visible precondition, like B3 of `vls` in the handoff document).

### 5.3 Nesting

The content of a token can be text of another language: a CSV line as a shell
argument (`"printf %s " + shlex.quote(",".join(fields))`), a URL in an HTML
attribute (`<a href="/s?q=` + html(urlenc(v)) + `">`).

* The specification declares, per token, the inner language of its decoded
  content. The outer language may *require* such a declaration (HTML `href`,
  the argument of `sh -c`); without it the position stays a finding.
* Depth is arbitrary.
* Encoder chains are checked layer by layer: the outer check shows that the
  token's content is exactly the inner text, the inner check runs on that text.
  Two tables compose to a table whose entries read back as strings.
* Lossy layers are allowed; their replacements are carried through the chain.
* A layer with no guard of its own (`Part.nest fmt body .raw`: the inner text is
  written as it is, e.g. the URLs of a `srcset` or a URL in an attribute) is
  checked for the texts the inner site can write, not for every text: the outer
  hole's guard (`nestGuard`) is a validator for `Tmpl.textRegex` of the inner
  template, an expression built from its constant text and an expression for each
  guard's output (`Guard.outRegex`). For a branch that is the image of its condition
  under its codec (`Codec.image`): each character class of the condition is replaced by
  what the codec writes for its characters (themselves, replacements, escapes). A
  validator writes what its condition matches; `json_encode` writes `"` only after a
  backslash; a CSV field without line breaks, quoted, is `"([^\r\n"]|"")*"`, so the record
  is safe in a log line. The image ignores that an earlier branch took some of the
  values; that only makes it larger. `SiteSpec.nest_raw_accepted` proves that every text
  the inner site writes passes that validator, which is the hypothesis of
  `nest_sound`. A counterexample is searched with texts the inner site writes
  (`SiteSpec.textWith`), so it is a real text, not one of the expression's.

### 5.4 Code without a contract

When the code does not determine the inner language:

1. **The inner language follows from a consumer in the code** (the content
   flows into `split`, `json.loads`, `sh -c`): the agent models that consumer.
2. **No consumer is visible** (a file for third parties, an external system):
   the token stays **opaque**. The verdict is *not proved (no contract)*, with a
   non-zero exit code, unless the specification marks the token
   `opaque "<reason>"`, a visible decision that review can see. If the agent
   picks a preset instead (RFC 4180), the report states it as an assumption.
3. **The outer language marks the position as code** (`href` with an open
   scheme, `onclick`, the argument of `sh -c`): opaque is not allowed, the
   verdict is *not proved*.

For a producer without a visible consumer the separators can only be guessed.
Characters of the constant text between two holes are probably separators; the
report gives a **lint hint** ("the value may contain `,`, which separates the
holes"), never a proof. The agent also looks for **test code** that shows how
the output is read; if there is none, that is a hint too. Black-box inference
from samples (logs, test data; Curley and Harang, SPW 2016) may *suggest* a
model and seeds for the differential test, never a proof.

This is a boundary of the approach, and deliberately so: applications that
exchange data without a defined contract are an architectural problem, which
proofs cannot fix. It is an open thread (§13).

## 6. Guards

A guard says how the program treats a hole's value. Every guard is checked by
evaluation for the context the analysis found; a failed check yields a
counterexample where one is found.

### 6.1 Replacement tables

A table maps characters to replacement text. Safety is proved *once*, for every
table and every context (`Core.Context.encOkAs_of_tableCheckAt`): only the
characters that are special in the context and those the table lists need
checking. A table may declare lossy replacements (`subst`: `c` is written so
that it reads back as the text `d`): the OWASP Java Encoder writes a space for control
characters, Spring's `ContentDisposition` drops them (`d` is empty), and a transliteration
writes `ue` for `ü`. The leaf then holds the value with these replacements. A value of
dropped characters alone is written as nothing. The check sees that, because it follows the
sub-mode the value ends in: where an empty value means something else (Java's `split`
drops an empty last field), the site is not proved.

A table lists finitely many characters. Python's `json.dumps(s)` (the default
`ensure_ascii=True`) writes *every* character outside ASCII as an escape
(`\u00e9`, and a surrogate pair `\ud83d\ude00` above U+FFFF), and URL encoders
(`encodeURIComponent`, `urllib.parse.quote`, `URLEncoder.encode`) write it as its
UTF-8 bytes in percent escapes (`%C3%A9`); no table can list them. The codec
`esc e t` covers both: the table `t` for the characters it lists, the escape
`e.text c` (`Core.uEscape c` or `Core.pctEscape c`) for every other character
outside ASCII, read back as `c` (`uescape t` and `pescape t` for short). The check
needs one fact from the context, for all such characters at once: `Context.uesc e`
names the sub-modes in which the lexer reads every escape back as its character,
and the sub-mode after it (with a proof, `uesc_ok`). A description gets it from
`Desc.uescOk` and `Desc.pctOk`, which follow the escape through the state table
one class of hex digits at a time and end with the built-in decoders `Out.flushU`,
`Out.flushU2` and `Out.flushP` (a UTF-8 sequence, strictly: no overlong form, no
surrogate); `Desc.uescOk_sound` and `Desc.pctOk_sound` prove it once for every
description. Seen through an outer layer (`after k o`, the inner site of a nest),
the codec keeps its escape when the outer layer reads the escape's characters back
as themselves (`Codec.escOf`, `escOf_spec`). A consumer that does not decode such
escapes (SQL) has no such sub-mode: the check fails as soon as a value may hold a
character outside ASCII.

A codec writes each character without looking at its neighbours. Some encoders replace
several characters as a unit: Spring's `SseUtils.appendFieldValue` and
`JavaScriptUtils.javaScriptEscape` write `\r\n` as one line break, but `\r` alone and `\n`
alone as one each. For them a guard has a step before its branches,
`Guard.rewrite rules g` (`Guard.replace` with strings): `Core.rewrite` replaces texts from
left to right (the first rule that fits; what it wrote is not looked at again), and `g`
treats the result. The leaf holds what `g` reads back for the rewritten value. The proof
needs nothing new from the context: `g` is safe for every value, so also for the rewritten
one, if the rules write only characters a value may hold (`rulesValid`, `valid_norm`). The
price is that the check does not know what rewriting removed: `\r` and `\n` still belong
into the table. A finite-state codec would know it, but would need the product of its state
with the context in the core.

### 6.2 Guarded alternatives

Some encoders choose the spelling by the value: CSV with minimal quoting,
`shlex.quote`, JSON string escapes. Such an encoder is a list of **branches**,
each `if the value matches R then prefix ++ table(value) ++ suffix`, the last
one usually unconditional. Each branch is checked from the hole's context over
the values that match its condition: the text must stay in the token and add
exactly the (normalised) value to its content. Branches may end in different
states of the automaton, as long as the token they form has the same kind and
the constant text after the hole continues the same way from each of them.

### 6.3 Validators

In some contexts escaping does not help (a number). A validator accepts or
rejects a value. Version 2 describes the accepted values as a **regular
language** (a regular expression, from `isdigit`, `re.fullmatch`, length
checks) instead of only a character set. The check explores the product of the
expression's derivatives with the context's automaton: every accepted value
must stay in the token and be read back as itself. This also handles empty
values correctly.

### 6.4 Raw

No encoding, no validation. Never safe, except where the language has no
special characters at all in the context.

### 6.5 Attack values

Counterexamples are searched with values **generated from the automaton**: from
the hole's context, a breadth-first search over the step function finds the
shortest texts that end the token, change the mode or produce another token
(`'`, `--`, `$(`, `<script`, a newline, a separator), over the alphabet of the
special characters of all reachable modes and the characters of the constant
text. Hand-written attack lists only add to these.

## 7. Specifications and verdicts

A specification describes one site: the consumer (a building block, possibly
with nested inner languages), the template, and the guard of each hole. `lake
exe check` reports for each site:

* *proved*: (R) holds; lossy holes, normalisations and opaque tokens marked
  `opaque "<reason>"` are listed;
* *counterexample*: a value, the text, and the tree it gives;
* *not proved*: with the reason, including *no contract* (§5.4), *parse tree
  differs, AST possibly equal* (§2.3) and *not supported* (§3, §4.2);
* *rejected*: the proofs use `sorry` or a non-standard axiom.

The exit code is 0 only if every site is proved. `SiteSpec.verdict_sound`
proves that *proved* means (R). A counterexample is evidence for the opposite:
`SiteSpec.not_sound_of_refutes` proves `¬ s.Sound` from two value sets the guards let
through, of the same form (`Val.like`: the same number of items in every list), whose
texts lex to tokens of other kinds, or one of which does not lex. A skeleton gives such
values tokens of the same kinds (`fill_shapes`; the kind of a token does not depend on
its content, `Format.shape_tok`), so no skeleton fits both. The search returns the two
sets with the counterexample (the harmless values and those with the attack). For a
counterexample of an inner site, `SiteSpec.not_sound_at` proves the same for the inner
site. A counterexample that shows only in what the consumer's parser makes of the
tokens (`Format.normalize`) does not refute (R) itself; `check --kernel` says so.

## 8. Internal representation

The generic core of version 1 stays the foundation:

* `Core.Lexer`: a state machine that reads one character per step and emits
  tokens, failing closed on whatever it does not model;
* `Core.Context`: the places where a value may go, with a sub-automaton for the
  inside of a token that does not see the content so far;
* `Core.analyze` and its soundness theorem; the guard checks by evaluation.

On top of it, a **format description**: states, character classes and actions
(add decoded text to the token, end the token and consume or re-read the
character, emit a separator, push a return state on a stack or pop one). The
library builds a `Core.Lexer` and a `Core.Context` from every description and
proves their obligations once, generically; a concrete description needs no
proof. The stack lives in the context's *frame*, which a value cannot change:
inside a token only steps without tokens and without stack operations run. So
nesting (nested comments, brackets, JSON) is covered by the same proofs, at any
depth. The input may end only with an empty stack. Token kinds are
part of the description, so tokens of different states can be the same kind
(§2.1).

There is no parser generator for now. Context-free building blocks are built by
hand on the description, as a deterministic pushdown automaton for the grammar
(`Blocks.Json.document`: `[` and `{` push the state after the value, `]` and `}`
pop it); a generator follows if their number grows.

## 9. From source code to the model, and testing the model

There is no front end per programming language. An **agent** reads the source
and writes the model: the consumer as building blocks, the template, the
guards. Four kinds of differential tests check the translation, all by
sending generated inputs as JSON lines to a small **adapter** in the target
language:

* **encoders and validators** (`lake exe difftest`): the real function and its
  model must give the same output, or accept the same values. With `--superset` the model
  may accept more: (R) holds for every value the guard accepts, so also for those of the
  code. Then a counterexample counts only if the code accepts its value;
* **whole sites** (`lake exe difftest --site`): the text the program builds and the text of
  the site for the same values must be equal. Only this test sees the constant text and
  the order of the holes. It does not support `join` and `terminated` yet, and it gives
  every hole a value of its own, so a program that writes one value into several holes
  cannot be compared;
* **consumers** (lexer difftest): the real consumer (`split`, `csv.reader`, a
  `wc -l` process) and the model must give the same fields for texts built from
  the template with attack values;
* **building blocks against runtimes and target systems**, in CI: PostgreSQL and
  MySQL (`db-cases`), dash and bash (`shell-cases`), html5lib (`html-cases`),
  Python, Java, Node.js, PHP and coreutils for the string operations (§4.2).

Test inputs are biased towards the characters that are special somewhere
(quotes, backslashes, separators, newlines, NUL, non-ASCII). For a hole they always
include `\r\n` and pairs of the characters its guard treats specially, so that a
replacement that depends on the neighbouring character shows up: a guard writes character
by character and cannot describe it.

## 10. Trusted base (not proved)

* That the agent translated the code correctly. Mitigated, not proved, by the
  differential tests.
* That `lake exe check` computes `verdict` correctly: it runs it as a program,
  not in the kernel. This one can be removed per site: the kernel evaluates
  `s.verdict.isProved = true` (`decide +kernel`), and `SiteSpec.sound_of_isProved`
  turns that into the statement (R), `s.Sound`, with Lean's standard axioms only
  (`Nonject.Examples.Kernel`: one site per building block, from under a second to
  about ten seconds). `lake exe check --kernel` does it for every proved site of a
  module without a theorem in the source: it states `s.Sound` with the proof
  `decide +kernel` writes and hands it to the kernel (`Check.kernelCheck`). For a
  counterexample it has the kernel check `¬ s.Sound` from the two value sets
  (`Check.kernelRefute`, §7): two lexings, from a tenth of a second to five seconds.
  It prints both theorems as source, to keep them. A verdict the kernel does not
  confirm (the compiled code differs from the definitions, as with an
  `implemented_by` in the model) is reported as not proved
  (`CheckFixtures/KernelMismatch.lean`).
  The building blocks made with `Fmt.build` are stored as literal state tables
  (`Fmt.Literal`): `states_of%` evaluates the builder when the module is compiled,
  and compiled code runs the builder itself (`implemented_by`), which is what
  produced the literal. `Fmt.build` numbers the states by their position in the
  list of all states, which the kernel can evaluate (slowly, for a large block);
  compiled code uses a hash map with the same numbers.
* That the building blocks match the real systems and runtimes: tested in CI
  for the versions and settings stated there, not proved.
* That token kinds are what the real lexer hands to its parser (§2.1).
* That the connection and the files use UTF-8; lone surrogates.
* That parameterised queries are safe in the database driver.
* Opaque tokens marked `opaque "<reason>"`.
* Lean itself and its kernel.

## 11. Tools and process

* `lake exe check` (with `--kernel`, also checked by the kernel), `lake exe
  difftest` (encoders, validators, whole sites, consumers),
  `lake exe axiom-audit`, the case generators for the CI comparisons.
* The agent skill `.claude/skills/verify-injection/` gives agents the loop:
  find the sites and their consumers → write the model → `lake exe check` →
  differential tests → on a counterexample, fix the code, never the check.
  It includes looking for test code and the hints of §5.4.

## 12. The version 1 models

The hand-written models of SQL, the shell and HTML (formerly `Nonject/Sql/`,
`Nonject/Shell/`, `Nonject/Html/`) are kept as **reference oracles** for the
tests, in `NonjectTest/Reference/`, with their namespaces unchanged. The
building blocks built on format descriptions must give the same result:
`lake exe reference-compare` runs both on the probe texts of each block, all
short strings over its special characters and random texts, and CI fails on
any difference that is not documented in `NonjectTest/Reference/*Block.lean`.
Users get only building blocks; there is no second way to write a language for
them. `NonjectTest/Reference/Verdicts.lean` compares the verdicts of the
example sites under both.

## 13. Open threads

* Contracts between applications that exchange data without a defined format
  (§5.4): to be addressed outside this package.
* Static inference of the consumer's structure from code (§4.4).
* A parser generator for context-free building blocks (§8).
* Further runtimes for the catalogue (§4.2).
* A part for a JSON value of unknown shape (`json_encode($array)`): today the
  specification writes the shape out, with `.join` for lists. A hole that stands for any
  JSON value would need a statement about a sequence of tokens in place of one.

## 14. Acceptance criteria, status and known limits

Version 2 is done when these run as examples, with their CI comparisons:

* `ls | wc -l`: plain `ls` gives a counterexample (a newline in a file name),
  an escaping `ls -b` is proved;
* the `vls` bug B1 from the handoff document: without escaping `:` a file name
  `a:` gives a counterexample, with the fix it is proved;
* a CSV-like format built with `",".join` and read with `split(",")` in Python
  and in Java, which also shows Java dropping trailing empty fields;
* all CI comparisons of version 1, against the reference oracles.

### Status

All five phases are implemented, in this order: (1) core, (2) building blocks,
(3) nesting and opaque tokens, (4) migration of SQL, shell and HTML, (5) skill,
README and the acceptance examples.

The acceptance examples are in `Nonject/Examples/AdHoc.lean`
(`lake exe check Nonject.Examples.AdHoc`):

| Site | Verdict |
|---|---|
| `ls \| wc -l` | counterexample `"a\nb"`: a name with a newline counts twice |
| `ls -b \| wc -l` | proved |
| `vls`, bug B1 | counterexample: a name ending in `:` (here `:`) reads as a header |
| `vls`, fixed | proved |
| `",".join` / Python `split(",")`, fields without `,` | not proved: `[]` and `[""]` give the same text |
| the same, non-empty list | proved |
| `String.join` / Java `split(",")`, fields without `,` | counterexample: an empty last field is dropped |
| the same, non-empty fields | proved |
| `", ".join` / Python `split(", ")`, raw | counterexample |
| the same, names without `", "`, non-empty list (Python and Java) | proved |
| `"--".join` / `split("--")`, parts without `--` | counterexample: a part ending in `-` moves the split |
| `csv.writer` / `csv.reader`, rows and fields | proved |
| server-sent event, `data` lines as Spring writes them (`\r\n` as a unit) | proved |
| the same, only `\n` handled | counterexample `"\r"` |
| a CSV record as a log line, fields without line breaks | proved |
| the same, line breaks allowed | counterexample |
| a report line without a reader, format assumed | counterexample, with the assumption and lint hints |
| the same, no contract | not proved (no contract), exit code 1 |

The consumers they use are compared in CI with Python, Java, `wc -l` and
`ls` (`scripts/test-blocks.sh`), and the hand-written `vls` reader with its
Python implementation (`lake exe difftest --consumer`, `scripts/test-difftest.sh`).

The SQL, shell and HTML blocks agree with the version 1 oracles on every
compared text except the documented differences: the shell block reads a quoted
keyword as the command name (`'if'`) as a word, where version 1 failed closed,
and a quoted digit before a redirection (`'2'>x`) as a word, where version 1 read
an IO number (in POSIX only unquoted digits are one; dash and bash agree).
PostgreSQL comments nest to any depth in both (the block counts them on its
stack). They are also compared, as before, with PostgreSQL 17 and MySQL 8.4,
dash and bash, and html5lib.

The JSON block (`Blocks.Json.document`, with the guards `pyDumps`, `pyDumpsAscii`,
`jsStringify`, `escapeInString`, `escapeInStringAscii` and `integer`) is compared in CI with Python's
`json.loads` (the tokens of the parsed value, keys in order) and Node's
`JSON.parse`, on generated texts, the probe texts of every transition and
documents nested up to 200 deep. Of the texts the block rejects, `json.loads`
accepts only the documented fail-closed cases: `NaN`, `±Infinity` and `\u`
escapes of lone surrogates (a pair is read as its character). Examples: `Nonject/Examples/JsonSpecs.lean`.

The URL block (`Blocks.Url.ref`, with the guards `encodeURIComponent`, `encodeURI`,
`pyQuote`, `pyQuoteNoSafe`, `pyQuotePlus` and `javaUrlEncode`) reads a URL reference
as browsers resolve it and servers read it: scheme, host, path segments (`.` and
`..` as dot segments), query parameters (`+` as a space) and fragment, percent
escapes decoded. In an HTML URL attribute a value that is all of the attribute's
value must be a nested site of it (`Desc.nestOnly`): `<a href="` +
`html.escape(url)` + `">` is *not proved*, the same with
`Part.nest Url.ref.format ["/search?q=", .hole pyQuotePlus] htmlEscape` is proved,
and `"/users/" + encodeURIComponent(name)` has the counterexample `..`. After
constant text that fixes the scheme a plain value is allowed as before (the HTML
is proved, the URL is not looked at). A nested site must be all of its token's
content (any format). The block is compared in CI with Python's `urllib.parse`
(all tokens) and Node's WHATWG `URL` (scheme and host), the encoders with Node,
Python and Java. Examples: `Nonject/Examples/UrlSpecs.lean`.

Two variants read the path as some servers do: `Url.refDecodedPath` decodes it
before it splits it (`%2F` separates segments; `/files/` + `quote(name, safe='')`
has the counterexample `../x`, written `..%2Fx`), `Url.refPathParams` reads `;` as
the start of a segment's parameters (`pathParam` tokens). The second is compared in
CI with Tomcat, through the Spring app of `tests/consumer`: every path of the
generated cases that Tomcat accepts gives the path the block reads (segments
without parameters, dot segments resolved); Tomcat rejects `%2F` by default, which
is the reason for a separate variant. The app's `/imgurl` writes `/img/` +
`UriUtils.encodePathSegment(name)` + `.png`, and the counterexample the checker
reports (`..;`) is replayed: the app's own `/img/{file}` then sees another file.
The decoded variant is compared with Python's `urllib.parse` (split also at
`%2F`).

The srcset block (`Blocks.Srcset.list`) is compared in CI with an implementation
of the HTML standard's algorithm in Python (`scripts/test-blocks.py`), including
that the browser keeps every candidate of a text the block accepts. Its URLs are
nested sites written as they are (§5.3): `"/img/" + encodeURIComponent(name) +
".png 1x, ..."` is proved, with `encodeURI` the value `x ,` writes `/img/x%20,`,
whose comma ends the candidate.

Verdicts can be checked by the kernel (§10): `Nonject/Examples/Kernel.lean` has a
kernel-checked theorem `s.Sound` for a proved site of every building block (SQL
for PostgreSQL and MySQL, `sh -c`, HTML, JSON, URL, a URL nested in HTML) and for
two ad hoc formats, and
`tests/consumer` one from another project. It also has a theorem `¬ s.Sound` for a
counterexample of every building block, and for the inner site of a URL nested in
HTML (`∃ t, s.innerPath? [0] = some t ∧ ¬ t.Sound`), each checked from the two value
sets. Evaluating the counterexample *verdict* in the kernel instead means evaluating
the search, which is feasible only for small blocks: a SQL site or a URL in HTML takes
2 s and 0.9 GB, while JSON, HTML and the whole `href` do not finish within 9 GB. `lake exe check --kernel` checks every proved site
and every counterexample of the given modules in the kernel (all 30 proved sites and
28 counterexamples of the examples and demos are confirmed; in CI: the ad hoc
examples, the URL examples and the project that requires nonject by git URL).

The kernel remembers every intermediate term, so what costs memory is the number of
small steps. Measured for `imageSrcset_sound` (three layers: a URL in a `srcset` in
HTML), time and peak resident memory of the `lean` process:

| | Time | Peak memory |
|---|---|---|
| before | 16.7 s | 4.2 GB |
| now | 3.8 s | 1.2 GB (0.6 GB of it are the libraries) |

All kernel checks of the example modules together went from 206 s to 29 s. What did it:

* a state is read from a long table by rows (`Core.lookupD`); before, each access walked
  through up to 2246 states of the HTML block, 0.1 s and 30 MB each time;
* `branchCheck` looks only at the characters of classes that can come first in the
  condition (`Regex.firsts`), and computes one derivative for all characters in the same
  classes (`Regex.deriv_congr`, `Context.candGroups`);
* sets of characters are numbers with one bit per character (`Core.hasChar`), which the
  kernel tests in one step; characters that are plain in a sub-mode are not run through
  the lexer (`Context.isPlain`);
* the library imports only the parts of `Lean` it needs (0.8 GB less in every process).

Compiled code runs the usual functions instead; `csimp` theorems say they are equal.

Verdicts that changed with the migration are all sharper, each with a
counterexample that the real system confirms:

* a hole after `ORDER BY` with a quote-doubling or backslash escaper
  (`sortByColumn`, `sortBooks`): version 1 said *not proved*, the block finds
  `1 OR 1=1`;
* a command name from a value (`commandFromValue`): the block finds `if`;
* an unquoted HTML attribute value with an escaper that leaves white space alone
  (`avatar`, `badge` in `tests/consumer`): the block finds `x\tx`, a new
  attribute; replayed through the Java code and the Spring app and parsed with
  html5lib in CI.

A number with a sign is one token of the SQL blocks where only an operand can follow
(`WHERE id = -5`, `IN (1, -5)`), so an integer variable there is proved for negative
values too (`orderByIdInt`). The lexer still reads `-` as an operator after a word: it
does not tell `LIMIT -5` from `price -5`. PostgreSQL reads `-5::int` as `-(5::int)`, so a
cast after such a number is an error of the block; the number's token covers the blanks
after it, so that `5` and `-5` leave the lexer in the same state. CI compares each such
query with the same query with parentheses around the number, on every database.

SQLite is a third dialect of the SQL block. It has no version 1 oracle; CI compares
strings, quoted identifiers, numbers and comments directly with the library that Python's
`sqlite3` uses.

The PHP blocks and guards (`Blocks.Php`) cover the standard library: `htmlspecialchars`
(by flags), `htmlentities`, `strip_tags` (a set of possible outputs, not an escaper),
`addslashes`, `mysqli_real_escape_string`, `PDO::quote`, `SQLite3::escapeString`, `(int)`,
`escapeshellarg`, `escapeshellcmd`, `json_encode` (by flags), `urlencode`, `rawurlencode`,
`fputcsv`, `ctype_digit`, and the readers `fgetcsv`, `str_getcsv`, `explode` (with and
without a limit), `preg_split` with a character class, and `json_decode`. A guard is named
after what the function does, not after a PHP version: `htmlspecialchars($s)` is
`htmlspecialcharsCompat` before PHP 8.1. CI compares all of them with PHP 8.3 and the
latest stable version (`scripts/test-php.sh`), on generated texts and values, and
`tests/consumer` has a small PHP program. Examples: `Nonject/Examples/PhpSpecs.lean`.

The JavaScript block (`Blocks.JavaScript.script`) reads the content of a `<script>` element
or of an event handler, as a nested site in HTML; there a plain value is *not proved*. It
covers what inline scripts need (names, operators, numbers, strings, comments) and is
compared in CI with acorn, tokens and comments, as a script and as a module. The HTML block
emits the content of a script as a token for it. Results (`Nonject/Examples/JavaScriptSpecs.lean`):
`json_encode($s)` in a script has the counterexample `<!--<script>`, which moves the end of
the script; with `JSON_HEX_TAG` it is proved; in `onclick`, `json_encode` followed by
`htmlspecialchars` is proved, `htmlspecialchars` alone has a counterexample, since the browser
undoes it before it reads the script.

### Known limits

* **Parsers' depth limits** are not modelled: the blocks accept any nesting
  depth, a real parser may reject a very deep document (Python's recursion
  limit). That is a rejection, never another reading.
* **Kernel checks of large blocks are slow.** A block of your own made with
  `Fmt.build`, without a literal table, takes the kernel minutes for thousands of
  states (HTML: seven minutes, against a second with the literal); store it with
  `states_of%` as the built-in blocks do (§10).
* **Regular-expression separators** (`re.split`, Java's `split` with a pattern)
  are not in the catalogue; literal separators of any length are (`Py.splitOn`,
  `Java.splitOn`, `Php.explode`), and so are character classes in PHP's `preg_split`
  (`Php.pregSplitClass`).
* **PHP functions left out on purpose**: `htmlspecialchars` with `double_encode: false`
  writes the value `&lt;` as it is, which reads as `<`: the structure is safe, but the
  value does not come back, so (R) is false; it would need a weaker statement ("same
  structure, content may change"). `fputcsv` and `fgetcsv` with the default escape
  character `\`: `["a\", "b"]` is written as `"a\",b` and read as one field. A test pins
  this; the fix is `escape: ''`. `htmlentities` with `ENT_HTML5` replaces pairs of
  characters by an entity. A table cannot say this, and `rewrite` (§6.1) neither: what a
  rule writes is still encoded by the table after it.
* **PHP's `''` in shell arguments**: since 8.3.38 (CVE-2026-128988) `escapeshellarg` and
  `escapeshellcmd` write `''` between a character outside ASCII and some of the characters
  that may follow (`'é''5'`). A codec writes character by character, and a `rewrite` rule (§6.1)
  would need every character outside ASCII listed, so the PHP guards leave it out. In the `sh -c` block it changes nothing: `Sh.run_quotes`. The
  comparison with PHP takes it out and asks a real shell that both texts mean the same.
* **PHP and locales**: `escapeshellarg` in the locale `C` drops bytes outside ASCII; the
  guard describes a UTF-8 locale. `fgetcsv` is modelled for ASCII white space.
* **Lossy encoders without a list**: a rule that replaces characters nobody can list (Spring's
  `ContentDisposition.filename(s, UTF_8)` decomposes characters outside ASCII and writes `_`
  for the rest) cannot be said with `subst`, which lists each character.
* **Rewriting is not followed**: the check of `rewrite rules g` (§6.1) covers every value of
  `g`, also those that rewriting never gives. `value.replace("\n", " ")` before `.raw`, written
  as a rule, is safe but *not proved*; written as a table it is proved. A nested site whose
  whole text is rewritten is *not proved*: a rule may fit across its holes.
* **The catalogue is small**: coreutils lines and NUL records, Python `split`,
  `split()`, `splitlines`, `csv.reader` and `shlex.quote`, Java `split`, the PHP
  functions above, JSON
  (`json.loads`, `JSON.parse`) with `json.dumps(s)`, `json.dumps(s,
  ensure_ascii=False)` and `JSON.stringify`, URLs with `encodeURIComponent`,
  `encodeURI`, `quote`, `quote_plus`, `URLEncoder.encode` and Spring's
  `UriUtils.encodePathSegment`, `srcset`.
* **Lossy layers in a nest** are supported when all branches of the outer guard
  share one codec; otherwise the nested site is *not proved*.
* **A token of its own at the end of the text**: if the last hole's token is followed by
  one that only the end of the text gives (`eor` of `csv.reader` for a record without a
  line break at its end), the site is *not proved*. With constant text after the hole
  (`AdHoc.csvLog`) it can be.
* **`csv.writer` with one empty field**: the writer's special case (`""`) is a
  separate guard (`Py.csvOnlyField`); with the general field guard, a row of
  one empty field reads as an empty row (a counterexample, correctly).
* **HTML URLs**: a URL attribute counts as fixed only through constant text with
  `:`, `/`, `?` or `#` before the hole; then a plain value is allowed and only the
  HTML is checked. A value that is all of the attribute's value must be a nested
  URL site; all of a `srcset` value a nested site of `Blocks.Srcset.list`. Values
  are not allowed in `style`, `<title>`, `<textarea>` or `<meta content>`, and in scripts
  and event handlers only as a nested site.
* **JavaScript**: the block is a tokenizer, and only a parser can tell a division from a
  regular expression: `/` outside comments fails closed. So do template strings, names with
  characters outside ASCII, numbers other than plain decimal ones, `<!` and `-->`. After a
  keyword a `-` counts as an operator, so `return ` + an integer is a counterexample for
  negative values; write `return (` + n + `)`. The checker cannot know whether the content of
  a script is JavaScript or JSON: the model names it.
* **srcset**: the block (`Blocks.Srcset.list`, the HTML standard's "parse a srcset
  attribute") fails closed on more than one descriptor per candidate, on `h`
  descriptors, on descriptors from a value, and on more than eight commas in a row
  at the end of a URL. A browser drops a candidate whose descriptors it does not
  accept; the block does not guess which.
* **URLs**: the block fails closed on what browsers repair (spaces, control
  characters, `\`, `http:x`, `///x`, `%2E` in a path) and on user information and
  `%` in a host; `file:///...` is rejected with it. How a server reads the path is
  a choice of block: `Url.ref` as RFC 3986 says (`%2F` inside a segment, `;` a
  character of it), `Url.refDecodedPath` for a server that decodes the path before
  it splits it (`%2F` separates segments; `%5C` fails closed), `Url.refPathParams`
  for one that reads `;` as the start of a segment's parameters (Java servlet
  containers). The checker cannot know which server reads the URL; the model
  names it. A value inside a `javascript:` or `data:` URL is code of another
  language (no contract). International domain names stay as written (a host from
  a value is compared as written, not as its punycode).
* **Static inference** of the consumer from code (§4.4) and black-box inference
  are future work; the agent writes the model and the differential tests check it.

## 15. Dependencies and conventions

* Lean pinned via `lean-toolchain`. No dependencies beyond Lean: no Mathlib, no
  Batteries, no `Plausible`. Random inputs come from a small generator of our
  own (`Nonject/DiffTest.lean`).
* Namespace `Nonject`; the generic core in `Nonject.Core`.
* All code, comments and documents are in English.

## 16. Related work

* Hermerschmidt, Kugelmann, Rumpe: *Towards More Security in Data Exchange:
  Defining Unparsers with Context-Sensitive Encoders for Context-Free
  Grammars*, IEEE SPW 2015.
* Su, Wassermann: *The Essence of Command Injection Attacks in Web
  Applications*, POPL 2006. Ray, Ligatti: *Defining Code-Injection Attacks*,
  POPL 2012.
* Curley, Harang: *Grammatical Inference and Machine Learning Approaches to
  Post-Hoc LangSec*, IEEE SPW 2016.
* Schröder, Cito: *Grammars for Free: Toward Grammar Inference for Ad Hoc
  Parsers*, ICSE-NIER 2022; *Static Inference of Regular Grammars for Ad Hoc
  Parsers*, OOPSLA 2025 (Panini).
* `lib-security-property` (Verus): record safety and structure safety for
  line-based formats, see `HANDOFF-langsec-lib-security-property.md`.
