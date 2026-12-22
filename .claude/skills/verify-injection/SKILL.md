---
name: verify-injection
description: Prove with Lean and the nonject package that the text a program builds from strings is free of injection, or find a concrete attack. Covers SQL, `sh -c` command lines and HTML, and ad hoc formats read back by other code (lines for `wc -l`, `",".join` read with `split(",")`, CSV, log lines, a hand-written reader). Use when asked to check existing code for SQL injection, command injection, XSS or broken record formats, or when writing new code that builds such text, in any language (Java, TypeScript, Python, PHP, ...).
---

# Verify the text a program builds with nonject

You model each place where the program builds text from constant parts and
values (a *site*) as a Lean `Nonject.Fmt.SiteSpec`, let Lean decide whether it is
injection-free, and test that your model matches the real code. Read
`docs/design.md` once for the background.

The ground rule: **you may change the program, never the check.** A failing
check is information. Do not weaken the model, the guards, the tests or the
nonject library to get a green result.

What `PROVED` means: for every value the guards let through, the consumer reads
the text as the same sequence of tokens as with harmless placeholders, and each
value's token holds exactly that value, decoded (statement (R), proved by
`SiteSpec.verdict_sound`). The expected tokens are computed by nonject, never
written by you.

## 1. Find the sites and their consumers

Find every place where text is built from values: `+`, `format`, f-strings,
templates, `join`, `StringBuilder`; in PHP `.`, `"...$x..."`, `sprintf`, `implode` and
`<?= ... ?>`. For each site note:

- the constant text, character for character, including spaces, quotes and
  newlines;
- each value inserted, and exactly what the code does to it first: an escaping
  function, a check, or nothing;
- lists written with `join` or a loop, and whether the list can be empty;
- **who reads the text**, the *consumer*:
  - a target system: PostgreSQL, MySQL, SQLite, a shell (`sh -c`, `os.system`,
    `shell=True`, `child_process.exec`), a browser;
  - other code of this or another program: `split`, `splitlines`, `csv.reader`,
    `explode`, `fgetcsv`, a loop over lines, `wc -l`, `xargs -0`, a hand-written parser;
  - nobody visible: a file or a message for a third party.

**Look for test code** that reads the output (round-trip tests, fixtures,
parsers in tests). It often shows the real consumer and its separators. If there
is none, say so in the report: it is a hint, not a blocker.

Parameterised queries (`$1`, `?` with bound parameters) need no site: the driver
keeps the value out of the query text. Note them as safe by assumption.

## 2. Write the model

If the project has no Lean setup yet, add a small Lake project next to the code
(for example in `nonject/`), with the same `lean-toolchain` as nonject and this
`lakefile.toml`:

```toml
name = "model"
defaultTargets = ["Model"]

[[require]]
name = "nonject"
git = "https://github.com/noncat-lang/nonject"
rev = "main"   # better: pin a commit

[[lean_lib]]
name = "Model"
```

Run `lake update` once, then put the specifications in modules of `Model`.
`tests/consumer/` in the nonject repository is a complete example for Python,
Java, TypeScript and PHP code; `examples/lean/Demo/` and `Nonject/Examples/` have more.

```lean
import Nonject
open Nonject Nonject.Core Nonject.Fmt Nonject.Encoder

/-- `escape_sql` in src/db.py: doubles single quotes. -/
def escapeSql : Table := .ofStrings [('\'', "''")]

def findUser : Fmt.SiteSpec where
  name := "find_user in src/db.py"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole (.table escapeSql), "'"]
```

### The consumer: a building block

Pick the block that mirrors the consumer. Its `.format` goes into `fmt`.

| Consumer | Block |
|---|---|
| PostgreSQL, MySQL, SQLite | `Blocks.Sql.postgres`, `Blocks.Sql.mysql`, `Blocks.Sql.sqlite` |
| `sh -c` command line (POSIX sh; dash and bash agree on it) | `Blocks.Sh.command` |
| an HTML document or fragment (HTML5 tokenizer) | `Blocks.Html.document` |
| JSON: Python `json.loads`, JavaScript `JSON.parse`, PHP `json_decode` | `Blocks.Json.document` |
| a URL (a request URL; inside `href`/`src` as a nested site, see below) | `Blocks.Url.ref` |
| a URL for a server that decodes the path before it splits it (`%2F` is `/`) | `Blocks.Url.refDecodedPath` |
| a URL for a Java servlet container (Tomcat, Jetty: `;` starts path parameters) | `Blocks.Url.refPathParams` |
| the value of `srcset` / `imagesrcset` (a nested site in HTML, see below) | `Blocks.Srcset.list` |
| JavaScript in `<script>` or an event handler (a nested site in HTML, see below) | `Blocks.JavaScript.script` |
| lines (`wc -l`, `while read -r`) | `Blocks.Coreutils.lines` |
| NUL-terminated records (`find -print0`, `xargs -0`) | `Blocks.Coreutils.nulRecords` |
| Python `s.split(c)`, `s.split()`, `s.splitlines()` | `Blocks.Py.split c`, `Blocks.Py.splitWs`, `Blocks.Py.splitlines` |
| Python `s.split(sep)`, a separator of several characters (`", "`) | `Blocks.Py.splitOn sep` |
| Python `csv.reader` (default dialect) | `Blocks.Py.csvReader` |
| Java `s.split(c)` (drops trailing empty fields) | `Blocks.Java.split c` |
| Java `s.split(sep)`, several characters, no regex metacharacters | `Blocks.Java.splitOn sep` |
| PHP `explode($sep, $s)`; with a limit `n` ≥ 1 | `Blocks.Php.explode sep`; `Blocks.Php.explodeLimit sep n` |
| PHP `preg_split('/[,;]/', $s)`; `'/[\s,]+/'`; with `PREG_SPLIT_NO_EMPTY` | `Blocks.Php.pregSplitClass [',', ';']`; `Blocks.Php.pregSplitClass (Blocks.Php.spaces ++ [',']) (many := true)`; `Blocks.Php.pregSplitNoEmpty cs` |
| PHP `fgetcsv`, `str_getcsv` with `escape: ''` | `Blocks.Php.fgetcsv sep`, `Blocks.Php.strGetcsv sep` |

For a check `sep not in field` (or `!field.contains(sep)`) use the validator
`Blocks.without sep`, with `Blocks.withoutNonEmpty sep` if the field must also be
non-empty. A separator that overlaps itself (`--`) needs more than that: a field
ending in `-` moves the split, and the check finds it.

Blocks are named per runtime because the same operation differs
(`"a,,".split(",")` is three fields in Python, one in Java). Every block is
compared with the real system or runtime in CI.

A consumer that matches no block (a hand-written reader, a loop over
characters, a regular expression with groups) is written as a `Desc`: states,
characters and actions (keep a character, drop it, add decoded text, close the
token, emit a separator, push a return state or pop one for nesting, fail). `vlsReader` in `Nonject/Examples/AdHoc.lean` and
`cronLine` in `NonjectTest/Fmt/Nest.lean` are examples; `Blocks.Json.document`
shows nesting with the stack. Model the reader as it
is, including what it rejects; let it fail (`.fail "..."`) on whatever you do
not model. Then test it against the real reader (step 4). Only deterministic,
context-free readers fit; for anything beyond that (length prefixes,
here-documents, backreferences), report *not supported*.

A URL in an HTML attribute is a nested site of the whole attribute value:
`"<a href=\"" + html.escape("/search?q=" + quote_plus(q)) + "\">"` is
`["<a href=\"", .nest Blocks.Url.ref.format ["/search?q=", .hole Blocks.Url.pyQuotePlus]
Blocks.Html.htmlEscape, "\">"]`. Without URL encoding inside, model the inner hole
as `.raw`: the URL block then finds `..`, `/`, `&` or `javascript:`.

A `srcset` value is a nested site of `Blocks.Srcset.list`, and each URL in it a
nested site of the URL block written as it is (`.raw`: nothing escapes the URL for
the list; the list is then checked for the texts the URL's site can write):
`["<img srcset=\"", .nest Blocks.Srcset.list.format [.nest Blocks.Url.ref.format
["/img/", .hole Blocks.Url.encodeURIComponent, ".png"] .raw, " 2x"]
Blocks.Html.htmlEscape, "\">"]`.

A value in a `<script>` element or an event handler is two layers. All of the element's
content, or of the attribute's value, is a nested site of the JavaScript block, in a script
written as it is (`.raw`), in an attribute with the HTML escaper:
`["<script>", .nest Blocks.JavaScript.script.format ["var user = ", .hole
(Blocks.Php.jsonEncode { hexTag := true }), ";"] .raw, "</script>"]` and
`["<a onclick=\"", .nest Blocks.JavaScript.script.format ["show(", .hole
Blocks.Json.jsStringify, ")"] Blocks.Html.htmlEscape, "\">"]`. Copy the whole script into the
site. If it has something the block does not read (a regular expression, a division, a
template string), report the site as not covered, or move the value: a small script that only
assigns it, a `data-` attribute (`<div data-user="...">` with the JSON block as nested site
and the HTML escaper as guard), or `<script type="application/json">` with
`Blocks.Json.document` as nested site. HTML escaping alone is wrong in both places: a script
is not unescaped, and an event handler is unescaped before the JavaScript is read. A plain
JSON writer is wrong in a script: `<!--<script>` in a string moves the end of the script, and
`JSON.stringify` and `json.dumps` also leave `</script>`; write `<` as `\u003C` (PHP:
`JSON_HEX_TAG`).

Which server reads a request URL decides the block: most read `%2F` as part of a
segment (`Url.ref`); a backend behind a proxy that decodes the path, or a file
server that unquotes before it splits, needs `Url.refDecodedPath`; a Java servlet
container `Url.refPathParams`. If you do not know, check with each that applies
and report the server as an assumption.

Normalisations *after* the split (`strip`, `lower`, `int`) are not part of the
consumer: they cannot change the structure. Mention them in the report. A
normalisation *before* the split (`line.strip().split(",")`) is part of it.

### The template: `parts`

| The code | Part |
|---|---|
| constant text | a string literal |
| a value | `.hole g` |
| `sep.join(items)` | `.join sep [body]`, with `(nonEmpty := true)` only if the code guarantees a non-empty list |
| one item plus a terminator per element (`for x: out += x + "\n"`) | `.terminated sep [body]` |
| a value that is itself text of another language (a CSV record in a log line, a command for `ssh`, a URL in `href`) | `.nest innerFmt [innerParts] g`, where `g` is the outer encoder (`.raw` if the inner text is written as it is); the nested site is all of the token's content (put constant text of the token into `innerParts`) |
| a value passed on to a consumer you cannot see, after a deliberate review | `.opaque g "<reason>"` |

### The guards

Choose each hole's guard by what the code **actually does**, not by what it
should do:

| The code | Guard |
|---|---|
| a character-replacement escaper | `.table t`, with `t` listing every replacement |
| a check (`isdigit`, `re.fullmatch`, length, `startswith`) | `.regex r`, the exact set of accepted values as a regular expression (`Nonject.Core.Regex`); if it cannot be written exactly (Unicode `\w`), a set that contains it (see `--superset`) |
| an escaper that chooses the spelling by the value (CSV minimal quoting, `shlex.quote`) | `.branches [...]`: each branch `{ cond, pre, codec, post }` |
| nothing | `.raw` |

Ready-made guards for common library functions:

- SQL: `Blocks.Sql.quoteDoubling`, `Blocks.Sql.backslashEscape`,
  `Blocks.Sql.mysqlRealEscapeString`, `Blocks.Sql.digits`, `Blocks.Sql.integer`
  (`-?(0|[1-9][0-9]*)`, the text of an integer variable; the hole's value is the text
  after the conversion);
- shell: `Blocks.Sh.sqEscape` (inside `'...'`), `Blocks.Sh.dqEscape` (inside
  `"..."`), `Blocks.Sh.shlexQuote` (Python's `shlex.quote`), also
  `Blocks.Py.shlexQuote`;
- HTML: `Blocks.Html.pyHtmlEscape`, `Blocks.Html.pyHtmlEscapeNoQuote`,
  `Blocks.Html.htmlEscape` (Spring's `HtmlUtils.htmlEscape(s, "UTF-8")`),
  `Blocks.Html.springHtmlEscape` (`HtmlUtils.htmlEscape(s)`, which also writes
  named references such as `&auml;`), and the OWASP Java Encoder's
  `Encode.forHtml`, `forHtmlContent` and `forHtmlAttribute` as
  `Blocks.Html.owaspForHtml`, `Blocks.Html.owaspForHtmlContent`,
  `Blocks.Html.owaspForHtmlAttribute`;
- JSON: `Blocks.Json.pyDumpsAscii` (`json.dumps(s)`, the default
  `ensure_ascii=True`: characters outside ASCII as `\u` escapes, quotes included, as
  a value), `Blocks.Json.pyDumps` (`json.dumps(s, ensure_ascii=False)`),
  `Blocks.Json.jsStringify` (`JSON.stringify(s)`), `Blocks.Json.escapeInString` and
  `Blocks.Json.escapeInStringAscii` (the same escapes inside quotes of the constant
  text: `json.dumps(s)[1:-1]`), `Blocks.Json.integer` (`-?(0|[1-9][0-9]*)`);
- URL: `Blocks.Url.encodeURIComponent`, `Blocks.Url.encodeURI`, `Blocks.Url.pyQuote`
  (`urllib.parse.quote(s)`, which leaves `/`), `Blocks.Url.pyQuoteNoSafe`
  (`quote(s, safe='')`), `Blocks.Url.pyQuotePlus` (`quote_plus`),
  `Blocks.Url.javaUrlEncode` (`URLEncoder.encode(s, UTF_8)`),
  `Blocks.Url.springEncodePathSegment` (Spring's `UriUtils.encodePathSegment`, which
  leaves `;`);
- PHP: see "PHP" below;
- JavaScript: `Blocks.JavaScript.springJavaScriptEscape` (Spring's
  `JavaScriptUtils.javaScriptEscape`, as in 7.1.1), inside quotes of the constant text;
- ad hoc: `Blocks.Coreutils.lsB` (`ls -b`), `Blocks.Py.csvField` and
  `Blocks.Py.csvOnlyField` (`csv.writer`).

Use the one for the function the code calls, even where another would also be
safe. An escaper that replaces some characters instead of escaping them (OWASP
writes a space for control characters) lists them in the table's `subst`
(`{ entries := ..., subst := [(c, [' '])] }`), with the text the output is read back as:
`(c, [])` for a character that is dropped, `('ü', "ue".toList)` for a transliteration. The
proved site then reads the value back with these replacements. Say so in the report: two
different values can become the same.

An encoder that treats several characters as a unit (`\r\n` as one line break, or
`replace("\r\n", "\n")` before it escapes) needs `.replace [("\r\n", "\n")] g`: the texts are
replaced first, from left to right, then `g` treats the result. Only texts of two or more
characters belong there. Single characters go into the table of `g` (with `subst` if they are
read back differently), because the check covers every value of `g`, also one with a `\r`
that a rule would have removed. Example: `sseData` in `Nonject/Examples/AdHoc.lean`.

### PHP

The guards are in `Blocks.Php` and named after what the function does. Look at the flags
and at the oldest PHP version the project supports (`composer.json`):

| The code | Guard |
|---|---|
| `htmlspecialchars($s)` since PHP 8.1; with `ENT_QUOTES`; Twig's `{{ }}` in HTML | `htmlspecialchars` |
| `htmlspecialchars($s)` before PHP 8.1; with `ENT_COMPAT` | `htmlspecialcharsCompat` (`'` stays) |
| with `ENT_NOQUOTES`; with `ENT_QUOTES` and `ENT_HTML5` | `htmlspecialcharsNoquotes`; `htmlspecialcharsHtml5` |
| `htmlentities($s)` since PHP 8.1; with `ENT_QUOTES` | `htmlentities` |
| `strip_tags($s)` | `stripTagsOutput`: no escaper, only the texts it can return |
| `addslashes`, `mysqli_real_escape_string` (inside `'...'`) | `addslashes`, `mysqliRealEscapeString` |
| `$pdo->quote($s)` (writes the quotes too) | `pdoQuoteMysql`; `pdoQuote` for PostgreSQL and SQLite, whose drivers cut the value off at a NUL: the program must reject it, otherwise `difftest` fails |
| `SQLite3::escapeString`, `pg_escape_string` | `sqliteEscapeString` |
| `(int) $x`, `intval($x)`, `sprintf('%d', $x)` | `int` (may be negative) |
| `ctype_digit($s)` | `ctypeDigit` |
| `escapeshellarg($s)` | `escapeshellarg`; since PHP 8.3.38 the adapter needs the `preg_replace` from its doc comment (an extra `''` that means nothing to `sh`) |
| `escapeshellcmd($s)` | `escapeshellcmdUnquoted`; it never keeps a value in one argument, so it is a finding |
| `json_encode($s)` for a string | `jsonEncode`, with the flags: `jsonEncode { unescapedUnicode := true, hexTag := true }` |
| `json_encode($n)` for an integer | `jsonEncodeInt` |
| `urlencode($s)`, a value of `http_build_query`; `rawurlencode($s)` | `urlencode`; `rawurlencode` |
| a field of `fputcsv($f, $row, $sep, '"', '')` | `fputcsv sep` |

- `json_encode` in a `<script>` needs `JSON_HEX_TAG`; in an event handler or a `data-`
  attribute `htmlspecialchars` around it.
- `json_encode($array)`: write the shape out as a site of the JSON block, with `.join` for a
  list. An array whose shape the code does not fix is *not supported*.
- `fputcsv` and `fgetcsv` without `escape: ''` are a finding: a field that ends in `\`
  swallows the next one (`fputcsv` writes `["a\", "b"]` as `"a\",b`, and `fgetcsv` reads
  one field). Report it, and model the site after the fix.
- `htmlspecialchars` with `double_encode: false` is *not supported*: the value `&lt;` comes
  back as `<`.
- `preg_match('/^\d+$/', $s)` accepts `"1\n"`; `is_numeric` accepts `" 1"`, `"1 "` and
  `"1e5"`. Neither is `ctypeDigit`: model what they accept, or fix the code with
  `ctype_digit`, `(int)`, or `\z` in place of `$`.
- In a template PHP drops one line break directly after `?>`: leave it out of the constant
  text.
- An adapter reads its lines with `fgets(STDIN)`; `examples/php/adapter.php` is one.

Never write `sorry`, `admit`, `axiom` or `native_decide`: the checker rejects
specifications that depend on them.

For a proved site the user wants as a theorem, have the kernel check the verdict
(no trust in the compiled checker), next to the specification:

```lean
set_option maxRecDepth 100000 in
theorem findCustomer_sound : findCustomer.Sound :=
  Fmt.SiteSpec.sound_of_isProved _ (by decide +kernel)
```

`decide +kernel` evaluates the verdict in the kernel: seconds for a site of the
built-in blocks. If it fails, the verdict is not `proved`; run `lake exe check`
for the reason. `lake exe check --kernel` does the same check without a theorem in
the model, and prints the theorem to copy.

For a counterexample, `lake exe check --kernel` prints a theorem `¬ s.Sound` with the
two value sets it found (`SiteSpec.not_sound_of_refutes`; for an inner site,
`SiteSpec.not_sound_at`). Copy it next to the specification when the finding should
stay on record, for example in a report or a regression test of the fix. Do not try
`decide +kernel` on a counterexample *verdict*: it evaluates the search and can run
out of memory.

### Code without a contract

When no consumer is visible (a file for a third party, an external system):

1. If a consumer exists in the code after all (the text flows into `split`,
   `json.loads`, `sh -c`), model it.
2. Otherwise set `contract := .none "<why>"`: the verdict is *not proved (no
   contract)*, exit code non-zero. If you assume a format instead (RFC 4180, "fields
   separated by `;`"), set `contract := .assumed "<what>"`; the report states the
   assumption and gives **lint hints**: characters of the constant text, probably
   separators, that a value may contain.
3. A token the consumer treats as code (`href` with an open scheme, `onclick`,
   the argument of `sh -c`, a crontab command) can never be opaque: model the
   inner language with `.nest`.

Report such sites as a design problem: applications that exchange text without a
defined format need a contract, which a proof cannot replace.

## 3. Check

```sh
lake build MyModel
lake exe check MyModel          # or: lake exe check --json MyModel
lake exe check --kernel MyModel # also checks proofs and counterexamples in the kernel
```

Use `--kernel` for the final run: proofs and counterexamples then rest on the kernel,
not on the compiled checker (seconds per site; a few GB of memory for the larger
blocks), and the report gives each as a theorem. A verdict the kernel does not confirm
is reported as not proved. Usually the compiled code and the definitions differ (an
`implemented_by` in the model): remove it. For a counterexample it can also mean that
only the content of tokens differs, not their kinds: report the finding with that caveat.
If the report says `SoundNorm fails`, the attack changes what the consumer's parser
returns (`normalize`), not the tokens before it: report it as a finding.

- `PROVED`: (R) for every value the guards let through, provided the model
  matches the code (step 4). Lossy holes and opaque tokens are listed.
- `COUNTEREXAMPLE`: a concrete value, the text it produces, the tokens the
  consumer sees and the tokens expected. This is a real finding. When the tokens
  are a lexer error (`01` as a JSON number, an unterminated string), the consumer
  rejects the text: report it as broken output rather than an injection, unless
  another value from the same search reads as different tokens.
- `NOT PROVED`: with the reason, for example:
  - a hole in a code position: a SQL keyword or identifier (`ORDER BY <hole>`
    with a value that cannot break out is still not data), the command name in a
    shell, a name in a script, `style` in HTML, a value in a script or event handler
    that is not in a nested site, a URL attribute whose
    scheme is not fixed by constant text before the hole (`href="` + value can
    be `javascript:`; `href="/users/` + value cannot, but then only the HTML is
    checked: model the whole URL with `.nest Blocks.Url.ref.format` to check the
    URL too). For a hole that chooses between names, write one fixed text per
    allowed name instead;
  - two holes in one token;
  - an integer that may be negative, in SQL: it is proved after `=`, `<`, `>`, `+`, `*`,
    `/`, `(`, `[`, `,` and `- `, where `-5` is one number. After a word (`LIMIT -5`), an
    operand or directly after `-` (`--5` is a comment) the checker reports a
    negative value as a counterexample; so does PostgreSQL's `-5::int`, which is `-(5::int)`. Fix the code: check
    for a minimum of 0 (`LIMIT`), or write parentheses around the value
    (`(` + n + `)::int`);
  - an empty list that cannot be told apart from a list with one empty item
    (`[]` and `[""]` give the same text): declare `nonEmpty` only if the code
    guarantees it, or fix the code;
  - *no contract* (step 2);
  - a construct outside the block (it fails closed): report it, do not call the
    site safe.
- `REJECTED`: the specification depends on `sorry` or an extra axiom. Fix the
  specification.

The exit code is 0 only if every site is proved.

## 4. Test the model against the code

**Encoders and validators.** For every hole whose guard is not `raw`, write an
adapter: a small program in the target language that calls the real escaper or
check. It reads `{"input": "..."}` lines from stdin and answers each line with
`{"output": "..."}` (escaper) or `{"accept": true|false}` (check; answer `false`
if the code rejects by throwing), flushing after each line. Then:

```sh
lake exe difftest MyModel MyModel.findUser 0 -- python3 adapter.py escape_sql
```

**A check you cannot write exactly.** If the code accepts values nobody can list (Python's
`\w` matches over 100,000 characters), let the guard accept **more** than the code, in the
simplest way (every character outside ASCII), never less, and never fitted to the test's
inputs. The proof then covers the code. Run `difftest` with `--superset`: values only the
model accepts are counted, not reported as mismatches. Say in the report that the guard
is a superset. If the site has a counterexample, check that the **code** accepts its value;
if it does not, the counterexample says nothing about the code, and the guard must be
narrower. Without this reason, do not use `--superset`: such a mismatch then means that
you misread the check.

**The whole text.** The tests above do not see the constant text: a template with a missing
or wrong part passes them. For every site without `join` and `terminated`, also write an
adapter that calls the real function that builds the text. It reads
`{"inputs": ["...", ...]}`, one value per hole from left to right (a nested site counts
with its own holes), and answers `{"text": "..."}`, or `{"reject": true}` if the code
rejects a value:

```sh
lake exe difftest --site MyModel MyModel.findUser -- python3 adapter.py find_user
```

Every hole gets a value of its own. If the program writes one value into several holes, or
the site has a `join`, this test does not apply: compare the constant text by hand and say
so in the report.

**Consumers you wrote as a `Desc`.** The adapter calls the real reader and
answers `{"text": "..."}` with `{"tokens": [["<kind>", "<content>"], ...]}` or
`{"reject": true}`:

```sh
lake exe difftest --consumer MyModel MyModel.myReader -- python3 reader_adapter.py
```

`tests/difftest/` has adapters of every kind (`site_extract.py`, `vls_reader.py`,
`py_csv_reader.py`). The library's own blocks are already tested in CI.

A mismatch means your model is wrong about the code. Fix the **model** so that it
describes the code as it is (often the code then turns out to be unsafe), or fix
the **code**. Never drop the adapter or narrow its inputs.

## 5. Act on the result

- Checking existing code: report every site with its verdict and, for each
  counterexample, the value, the text and the tokens. Report what is outside the
  model, the sites without a contract, the lint hints, the normalisations, and
  whether test code showed the consumer.
- Building new code: prefer parameterised queries, argument vectors instead of
  `sh -c`, template engines with auto-escaping, and library writers (`csv`,
  `json`) over `+` and `join`. If the code must build text, use an escaper and a
  check that the check proves and the differential test confirms, and keep the
  specification and the adapter next to the code. Repeat steps 3 and 4 after
  every change to a site.

Even a proved site says nothing about what the consumer does with a value's
content: report a shell argument that a program runs as code (`sh -c`, `eval`,
`find -exec`, `ssh`) or reads as an option (a value starting with `-` without
`--` before it), `%` and `_` in a SQL `LIKE` pattern, and dynamic SQL.

Always state the trust base with the result: the model's translation of the
code (tested, not proved); the compiled checker, unless the site has a
kernel-checked theorem; the building blocks (tested in CI against
PostgreSQL 17, MySQL 8.4 and SQLite, dash and bash, html5lib, acorn, and the Python, Java
and PHP runtimes, not against every version or browser); UTF-8 text; the driver for
parameterised queries; every `opaque` token and `assumed` contract.
