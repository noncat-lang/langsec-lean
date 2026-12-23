# Prior work on binding running code to a proved spec

Research for [#39](https://github.com/noncat-lang/nonject/issues/39), input for
[#42](https://github.com/noncat-lang/nonject/issues/42). Sources read in December 2026.
*Inferred* marks our own conclusions. Nothing here chooses a mechanism.

## Short answer

- Three routes give more than a test: a verified compiler, an **unverified generator
  whose every output is checked by a proved checker**, and a **proved run-time check**.
  Leroy shows that the second is as strong as the first [Leroy §2.2].
- We found **no verified generator** whose output is PHP, Java, JavaScript or Python
  source. Tools that emit such source leave the printer unproved; some printers were wrong.
- W2 depends on the language. Lean 4 semantics now exist for JavaScript, JVM bytecode
  and Python, all weeks old. For PHP we found only a K semantics of PHP 5 from 2014.
- W3 trusts Lean's compiler and runtime. A route to verified WASM exists, but it is
  partial and has no string literals.
- W4 has strong precedent (verified validators; run-time SQL checks), but we found no
  machine-checked proof of a run-time injection check. It protects only if its lexer
  reads text as the real consumer does.
- No mechanism removes the glue: string conversion, the wrapper, and making sure that
  the verified path is the one that runs.

## Comparison

"Fit" is about builders made of constants, concatenation, table lookup and loops.

| Work | Proves | Artefact | Trusts | Fit |
|---|---|---|---|---|
| **(a) Generation and compilation** | | | | |
| [CompCert] | Semantic preservation | C AST → assembly AST | Semantics, parser part, assembler, linker, Coq extraction | Only via C |
| [CompCert4Lean] | Same, ported to Lean | C AST → x86-64 AST | Also Lean's compiler and runtime | Only via C |
| [CakeML] | Compiler correctness, bootstrapped | ML → machine code | HOL4, machine model | Core only |
| [Fiat-Crypto] | Arithmetic code matches spec | Internal AST; proved to Bedrock2 only | All other printers, incl. Java | Pattern for W1 |
| [EverParse], [KaRaMeL] | Parser refines format spec, memory safety | F\*/Low\* source | F\*, Z3, KaRaMeL, C compiler | Core only |
| [Dafny] | Program meets contracts | Dafny source | Verifier, compiler to Java/JS/Python | Pattern for W1 |
| [JS\*] | Full abstraction, on paper | ML-like source → JS model | Model = browser | Shows JS hazards |
| [CertiCoq-Wasm] | Code generation correct | λANF → WebAssembly | Some pipeline steps, glue | Core as WASM |
| [leanfran] | Nothing about its emitters | Lean → PHP, Java, TS, Python, WASM | Emitters, runtimes | W1 as a product |
| **(b) Translation validation** | | | | |
| [Tristan–Leroy] | Validator is correct | Each compiler run | Coq, extraction | Pattern |
| [seL4 binary] | Binary refines C semantics | gcc output | Checker, SMT, ISA model | Pattern |
| [LR(1) validator] | Accepted automaton = grammar | Each generated parser | Coq, extraction | Pattern, incl. tables |
| [jvm2lean] | Bytecode ⇔ lifted form, per method | JVM bytecode | JVM model, transcriber | Java |
| **(c) Checks and certificates** | | | | |
| [Certifying algorithms] | Accepted output is correct | Each run | Checker | Pattern for W4 |
| [SqlCheck] | Check accepts iff no injection, on paper | Each query | Grammar, marker placement | W4 relative |
| [CANDID] | Same parse tree as a benign run | Each query | Transformation, parser | W4 relative |
| [Diglossia] | Isomorphic parse trees, no user code | Each query | Its parser = database's parser | W4 relative |

## Notes per family

### (a) Verified generation and compilation

**What must be preserved.** It is enough to preserve the property of interest; full
semantic preservation implies it for every property [Leroy §2.1]. This matches the map's
wording "at least for the injection property".

**The last step to text is the weak one.** Fiat-Crypto proves its pipeline, but only the
Bedrock2 backend has a proof; "none of the other backends have any proofs about them".
Its Java backend is listed as unmaintained and "Known Buggy" [Fiat-Crypto, *Status of
Backends*]. For Dafny, "soundness bugs have been found" in verifier and compiler
[Dafny→CakeML]; that paper gives a verified compiler for an imperative subset, but to
CakeML, not to a host language.

**The closest industrial precedent for W1** is AWS's authorization engine: proved in
Dafny, translated to readable Java by a deliberately simple, **unverified** compiler, then
compared with the old engine on 10^15 samples. The mismatches found included "unicode
string representation" [AWS authorization].

**The closest tool.** [leanfran] (created November 2026, Apache-2.0) does both directions:

- *Lean to host source* for PHP, Java, TypeScript, Python and others. Emitters and
  runtimes are "Trusted (TCB)", tested against Lean's C backend.
- *Host function to Lean*, with a kernel-checked refinement theorem. The translator and
  its model of the host language are again trusted.

Its PHP subset has `.`, `.=`, `foreach` over lists and `match`, but excludes associative
arrays, string indexing and interpolation, and lists no `strtr` or `str_replace`
([PHP guide][lf-php], *PHP subset*). Table-driven escaping is therefore outside it
(*inferred*). The second direction reads source code, which design.md §3 rules out.

**Generated JavaScript meets a hostile context.** [JS\*] (POPL 2013) needs wrappers
because other scripts can redefine prototypes. Imported strings go through `x + ""`,
since an object's `toString` may answer differently the second time. The authors
corrected a wrapper after publication, for real browsers.

### (b) Translation validation

An untrusted generator plus a *verified* validator gives guarantees as strong as a
verified compiler; this pays off if the validator is smaller and simpler than the
compiler. Validators may reject correct output [Leroy §2.2]. Examples:

- [Tristan–Leroy]: validators for instruction scheduling, proved in Coq.
- [LR(1) validator]: the parser generator stays untrusted; soundness, safety and
  completeness are proved for every automaton that passes (Theorems 1 to 3).
- [seL4 binary]: unmodified gcc output for 9,500 lines of C. This removes the compiler
  from the trusted base, but the checking tool is trusted.
- [EverParse] (§ on the trusted base): its generator is not trusted, because F\* checks
  each generated parser again.
- [jvm2lean]: an untrusted lifter emits, per method, a proof that the bytecode ends with
  outcome *o* iff the lifted form does. The Lean kernel checked this for 6,004 methods.

We found no such work for generated PHP, JavaScript or Python. The validator needs a
semantics of the target language, as W2 does (*inferred*).

### (c) Proof-carrying code and run-time checks

**General principle.** A certifying algorithm returns a result and a witness; if the
checker accepts, the result is correct even when the program is not
[Certifying algorithms]. Checkers have been verified and combined with such programs
[Verified checkers]. In proof-carrying code only the client's checker is trusted, and it
can itself be verified [Leroy §2.2].

**Run-time injection checks** all compare structure, as W4 would:

- [SqlCheck] (POPL 2006): marks inputs with random delimiters and parses with an
  augmented grammar. Theorem 3.10 (paper proof): the query passes iff it is in the
  language and no injection. Placing markers and calls is manual. For JSP the checker
  was called through JNI. About 3 ms per query.
- [CANDID] (CCS 2007): runs a benign copy of the computation and compares parse trees.
  3.2 % to 40 % overhead.
- [SQLGuard] (SEM 2005; **only the authors' slides read**): compares the tree of the
  text with literals in place of user input against the actual tree. This is the closest
  relative of W4's skeleton.
- [Diglossia] (CCS 2013): tracks origin inside the PHP interpreter. If its grammar
  differs from the database's, it has false positives **and false negatives** (§5).

**Limits.** [Ray–Ligatti] prove that neither static nor black-box mechanisms can
precisely detect code injection in general (Theorems 11 and 12); a mechanism that knows
which symbols came from input can (Theorem 13). W4 avoids tracking only because the sink
gets template and values separately (*inferred*).

**Checked must equal used.** EverParse3D validates and copies in one pass, so that a
concurrent writer cannot change a message after the check [EverParse3D].

## Language semantics

| Language | Semantics | Coverage | State |
|---|---|---|---|
| **PHP** | [KPHP] (K, ECOOP 2014) | PHP 5 core. Passed 97 of 216 Zend `lang` tests. Missing: "most escape characters", namespaces, closures; few library functions | [Repository][KPHP repo] last pushed July 2015 |
| **Java** | [K-Java] (K, POPL 2015) | All of Java 1.4; few library classes; no generics or lambdas | [Repository][K-Java repo] last pushed 2021 |
| | [jvm2lean] (Lean 4) | JVM bytecode; the JDK's own bytecode is executed, incl. string concatenation and `StringBuilder`; about 258,700 test cases, none disagreeing, some 3,700 unsupported or environment-dependent ([report][jvm-report] §2) | Created Nov 2026; pinned to one JDK build on macOS arm64; no licence found |
| **JavaScript** | [JSCert] (Coq, POPL 2014) | ES5 core; no `for-in`, no String or Array library | Last pushed Feb 2024 |
| | [KJS] (K, PLDI 2015) | ES5.1 core, all 2,782 core tests | Last pushed 2016 |
| | [ESMeta] (Scala) | Extracted from the current standard, runs test262 | Active, but no proof assistant |
| | [lean262] (Lean 4) | Whole current draft; 98.1 % of Test262 files pass | Created Dec 2026, "highly experimental", AI-written, partially reviewed; Apache-2.0 |
| **Python** | [PySem] (Lean 4) | Subset of 3.13. 1,730 programs: 1,200 agree, 465 refused, 43 wrong | Paper Dec 2026; code not found |
| | [CPython in Lean] (Lean 4) | C code of 3.15 function by function, incl. `PyUnicode_Concat`, `Join`, `translate`; source→bytecode compiler not modelled ([coverage][py-codegen]) | Created Nov 2026, AI-written, Apache-2.0, active |
| | [λπ] (2013), [K-Python] (3.3), [Köhl] (3.7) | Subsets | Old |

A generated builder needs only a small fragment, so nonject could define its own. Its
agreement with the real runtime would then be tested, not proved, as in every row above
(*inferred*). The fragment would still have to cover:

- **String literals.** The printer's escaping is part of the generator, and
  KPHP lacks most of PHP's.
- **String types.** Lean's `Char` is a [Unicode scalar value][lean-char]. PHP strings are
  [bytes][php-string]; Java and JavaScript strings are [UTF-16 units][java-string]
  ([ECMA-262][js-string]), so lone surrogates occur; Python strings are
  [code points][py-string], surrogates included.
- **Table lookup.** PHP's [`strtr`][strtr] tries the longest key first and does not
  search replaced text again; [`str_replace`][str_replace] works left to right and may
  replace an inserted value. They are different functions of the same table.
- **Rebinding.** In JavaScript, built-in functions can be redefined (see [JS\*]).

## Shipping verified cores

| Project | How it ships | What it says about the rest |
|---|---|---|
| [HACL\* in CPython][cpython-hacl] | Generated C copied in at a pinned revision; a [script][cpython-refresh] edits includes and names | "Never manually edit". The verified HMAC is only a [fallback][whatsnew] if OpenSSL's is unavailable |
| [Linux Curve25519][linux-25519] | Fiat-Crypto C in the tree | "it has been tweaked to be suitable for use in the kernel" |
| [Firefox 57][firefox] | HACL\* Curve25519 in NSS | — |
| [EverCrypt] | C and assembly library | Subject to "bugs in unverified host applications"; a checking API for them is planned |
| [EverParse3D] | C validators in the Windows kernel | KaRaMeL and front end are in the trusted base (§3.1) |
| [HACL\* packages][hacl-packages] | Rust, OCaml and JavaScript bindings; WASM build on [npm][hacl-wasm] | — |
| [CertiCoq-Wasm] | WASM module, called from JavaScript or a blockchain | Can fail only through "a mistake in the glue code", unverified and adapted per contract (§4.2) |
| [Cedar] | Lean model proved; **separate** Rust code ships, linked by differential and property testing (21 bugs found) | Shipping C extracted from Lean was possible "in principle", but judged hard to maintain and operate |
| [Lasm] | Lean → WASM for Node, browsers, edge platforms; version 0.11 | Lean, Lasm and the JavaScript runtime are trusted |

## Consequences for W1 to W4

**W1, generated source, tested**

- Precedents (AWS, Fiat-Crypto, leanfran) all call the generator trusted. Known failures
  lie in the printer and in string representation.
- Testing alone does not meet the hard requirement. A proved per-output validator would;
  it needs a target semantics, so W1 then shares W2's main cost (*inferred*).

**W2, verified generator**

- No precedent found for these four source languages.
- By Leroy's argument, a proof per generated builder is as strong as a proof of the
  generator. The generator may then stay untrusted (*inferred*).
- Readiness differs: Lean 4 material exists for JavaScript, the JVM (bytecode, so `javac`
  is outside the proof but its output is inside) and Python. PHP needs new work.
- The Lean semantics found are one to two months old and largely AI-written or unreviewed.
  Their pinned Lean versions (4.35.0 to 4.37.0) differ from nonject's 4.37.1.

**W3, one shared core**

- Same trust as CompCert4Lean and PySem accept: Lean's compiler, the C compiler and the
  runtime. Lean's manual says so for compiled evaluation, and includes every
  `@[implemented_by]` and `@[extern]` [Lean axioms]. Strings are such a case: compiled code
  uses a [special representation][lean-strings], not the logical model.
- Peregrine compiles Lean to WASM with verified compiler and printer. Its Lean front end
  is only [partially verified][peregrine-front] and does **not support string literals**.
  Constants would have to be encoded as other data (*inferred*).
- First-order interfaces are safer: verified extraction to OCaml guarantees safe
  interoperation for first-order data, while higher-order use can crash
  [Verified extraction].
- With native FFI, module initialisation is not thread-safe, and foreign threads must be
  registered [Lean FFI]. This matters for PHP, Java and Python servers (*inferred*).
- The conversion between host strings and Lean strings is on the trusted path in both
  directions; it must reject what is not Unicode scalar text (*inferred*).

**W4, check at the sink**

- Fits the verified-validator pattern: one theorem, "for every text, skeleton and values,
  accepted implies same tree", covers any builder, in any language, with any loop
  (*inferred*). It is a static theorem about the checker, but what it says about a program
  run holds only for texts that were checked.
- It inherits W3's trust, plus: the wrapper is on every path to the sink; skeleton and
  values reach it independently of the text; the checked string is the one sent.
- It does not weaken the dependence on the building block: with a wrong lexer, checks
  accept attacks [Diglossia §5].
- A builder bug becomes a rejected request, so availability still depends on the builder.
- Cost: published checks took milliseconds or less than half of the run time, on hardware
  of 2006 to 2013. Lean in WASM or through FFI was not measured.

**All four**

- Combinations are normal in prior work: generated code plus differential tests, or an
  untrusted generator plus a proved check.
- The verified path must be the one that runs. CPython's fallback is a case where it
  usually is not (*inferred* from the text); [#40](https://github.com/noncat-lang/nonject/issues/40) covers this.

## Not established

- **Absence claims** ("none found") rest on our searches, not on a proof of absence.
- None of the Lean semantics or tools was built or run; their numbers are their own.
- Whether lean262, jvm2lean or CPython in Lean is practical for proofs about string
  builders. jvm2lean's `StringBuilder` proofs cover small cases only.
- Whether [thales] (Lean 4 semantics of a growing JavaScript fragment) covers what we need.
- Licence of jvm2lean; availability of PySem's and CompCert4Lean's code.
- Read only as abstract: [Verified extraction] (plus its README) and the
  [HACL\* → WebAssembly paper][haclwasm-paper]. Not reachable: Necula's PCC paper (we rely
  on Leroy's account), the SQLGuard paper, the Fiat-Crypto Java issue itself.
- Whether any of the run-time SQL checkers is still maintained.

[Leroy §2.1]: https://xavierleroy.org/publi/compcert-CACM.pdf
[Leroy §2.2]: https://xavierleroy.org/publi/compcert-CACM.pdf
[CompCert]: https://compcert.org/man/manual001.html
[CompCert4Lean]: https://arxiv.org/abs/2611.21084
[CakeML]: https://cakeml.org/
[Fiat-Crypto]: https://github.com/mit-plv/fiat-crypto/blob/master/README.md
[Fiat-Crypto, *Status of Backends*]: https://github.com/mit-plv/fiat-crypto/blob/master/README.md
[EverParse]: https://www.usenix.org/system/files/sec19-ramananandro_0.pdf
[EverParse3D]: https://microsoft.com/en-us/research/uploads/prod/2020/02/EverParse3D.pdf
[KaRaMeL]: https://github.com/FStarLang/karamel/blob/master/README.md
[Dafny]: https://dafny.org/dafny/DafnyRef/DafnyRef
[Dafny→CakeML]: https://arxiv.org/abs/2512.05262
[JS\*]: https://www.microsoft.com/en-us/research/wp-content/uploads/2013/01/js-star.pdf
[CertiCoq-Wasm]: https://www.cl.cam.ac.uk/~jp622/certicoq-wasm.pdf
[leanfran]: https://github.com/conao3/lean-leanfran/blob/master/README.md
[lf-php]: https://github.com/conao3/lean-leanfran/blob/master/docs/php-guide.md
[AWS authorization]: https://cdn.amazon.science/bb/40/22ac44f84f6d8eb625ac9666a00f/formally-verified-cloud-scale-authorization.pdf
[Tristan–Leroy]: https://xavierleroy.org/publi/validation-scheduling.pdf
[seL4 binary]: https://trustworthy.systems/publications/nicta_full_text/6449.pdf
[LR(1) validator]: https://xavierleroy.org/publi/validated-parser.pdf
[jvm2lean]: https://github.com/andrasfe/jvm2lean/blob/main/TRUST.md
[jvm-report]: https://github.com/andrasfe/jvm2lean/blob/main/REPORT.md
[Certifying algorithms]: https://people.mpi-inf.mpg.de/~mehlhorn/ftp/CertifyingAlgorithms.pdf
[Verified checkers]: https://arxiv.org/abs/1301.7462
[SqlCheck]: https://web.cs.ucdavis.edu/~su/publications/popl06.pdf
[CANDID]: https://typeset.io/pdf/candid-preventing-sql-injection-attacks-using-dynamic-49iat5tu1i.pdf
[SQLGuard]: https://sivilotti.github.io/research/publications/sem05_talk.pdf
[Diglossia]: https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/diglossia-ccs-2013.pdf
[Diglossia §5]: https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/diglossia-ccs-2013.pdf
[Ray–Ligatti]: https://cse.usf.edu/~ligatti/papers/code-inj.pdf
[KPHP]: https://www.doc.ic.ac.uk/~maffeis/phpsemantics/files/kphp.pdf
[KPHP repo]: https://github.com/dfilaretti/KPHP
[K-Java]: https://formal-systems-laboratory.github.io/fsl/papers/2015/bogdanas-rosu-2015-popl/bogdanas-rosu-2015-popl.pdf
[K-Java repo]: https://github.com/kframework/java-semantics
[JSCert]: https://www.doc.ic.ac.uk/~mbodin/esplorado/popl14.pdf
[KJS]: https://formal-systems-laboratory.github.io/fsl/papers/2015/park-stefanescu-rosu-2015-pldi/park-stefanescu-rosu-2015-pldi.pdf
[ESMeta]: https://github.com/es-meta/esmeta/blob/main/README.md
[lean262]: https://github.com/formal-js/lean262/blob/main/README.md
[thales]: https://github.com/lakatos-ts/thales/blob/main/README.md
[PySem]: https://arxiv.org/abs/2612.07467
[CPython in Lean]: https://github.com/Broyojo/python-formalization/blob/main/README.md
[py-codegen]: https://github.com/Broyojo/python-formalization/blob/main/coverage/methods/Python__codegen.c.tsv
[λπ]: https://cs.brown.edu/research/plt/dl/lambda-py/lambda-py.pdf
[K-Python]: https://github.com/kframework/python-semantics/blob/master/README.md
[Köhl]: https://arxiv.org/abs/2109.03139
[lean-char]: https://lean-lang.org/doc/reference/latest/Basic-Types/Characters/
[lean-strings]: https://lean-lang.org/doc/reference/latest/Basic-Types/Strings/
[php-string]: https://www.php.net/manual/en/language.types.string.php
[java-string]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/String.html
[js-string]: https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html
[py-string]: https://docs.python.org/3/reference/datamodel.html
[strtr]: https://www.php.net/manual/en/function.strtr.php
[str_replace]: https://www.php.net/manual/en/function.str-replace.php
[cpython-hacl]: https://github.com/python/cpython/blob/main/Modules/_hacl/README.md
[cpython-refresh]: https://github.com/python/cpython/blob/main/Modules/_hacl/refresh.sh
[whatsnew]: https://docs.python.org/3/whatsnew/3.14.html
[linux-25519]: https://github.com/torvalds/linux/blob/v6.12/lib/crypto/curve25519-fiat32.c
[firefox]: https://blog.mozilla.org/security/2017/09/13/verified-cryptography-firefox-57/
[EverCrypt]: https://www.microsoft.com/en-us/research/wp-content/uploads/2019/10/evercrypt.pdf
[hacl-packages]: https://github.com/cryspen/hacl-packages/blob/main/README.md
[hacl-wasm]: https://registry.npmjs.org/hacl-wasm
[Cedar]: https://arxiv.org/abs/2407.01688
[Lasm]: https://github.com/Millillion/lasm/blob/main/README.md
[Lean axioms]: https://lean-lang.org/doc/reference/latest/Axioms/
[Lean FFI]: https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/
[peregrine-front]: https://github.com/peregrine-project/peregrine-tool/blob/main/doc/frontends.md
[Verified extraction]: https://rocq-prover.org/papers/verified-extraction-from-coq-to-ocaml
[haclwasm-paper]: https://www.microsoft.com/en-us/research/publication/formally-verified-cryptographic-web-applications-in-webassembly/
