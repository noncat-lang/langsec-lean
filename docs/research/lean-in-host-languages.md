# Can Lean code from nonject run inside PHP, Java, Node and Python?

Research for issue #38, December 2026. Lean version: v4.37.1 (`lean-toolchain`), the
latest stable release at that time; `master` is 4.39.

Every claim has one of these marks: a link (stated by that source), **measured** (run
for this note, see [Measurements](#measurements)), or **inferred** (our conclusion).

## Short answer

**Natively yes, on Lean's supported platforms, with real costs. As WASM only without
official support.**

- Lean compiles to a C-ABI shared library that all four languages can load. The
  interface is documented but "should be considered unstable".
- With the official toolchain, that library needs `libleanshared.so` (258 MB, 183 MB
  stripped) on Linux: the static runtime cannot be linked into a shared library.
- Upstream has built nothing for WASM since v4.15.0. Third parties do it on their own.
- Stack overflow, out-of-memory and internal errors in Lean end the host process. An
  ordinary Lean `panic!` instead continues with a default value.
- Initialisation starts a thread. In forking servers it belongs after the fork.
- Bytes that are not valid UTF-8 must be rejected at the boundary. Lean's checked
  constructor silently replaces them, and its unchecked one makes the lexer read a text
  that differs from the bytes.
- `lake exe check --kernel` covers the verdict, not the executed code. W3 and W4 both add
  Lean's compiler, its runtime, 12 `implemented_by` replacements and the boundary code to
  the trusted base.

## 1. Native library

**How.** `@[export sym]` gives a definition a C symbol; the C signature follows from the
Lean type ([manual, FFI][ffi]). Lake has the library facets `static`, `static.export` and
`shared` ([manual, Lake][lake]). The Lean repository has a working example of a C program
that calls a Lake `shared` library ([reverse-ffi][rffi]).

**Status.** The manual says: "The current interface was designed for internal use in Lean
and should be considered unstable" ([manual, FFI][ffi]). No C header is generated for
exported functions; that is an open request ([#5829][i5829]).

**What gets linked.**
- The `shared` facet's output contains only the package's own code. The example links it
  with `-lleanshared` and copies Lean's shared libraries next to it to be portable
  ([Makefile][rffimake]).
- A single self-contained library is not possible with the released archives on x86-64
  Linux. `libleanrt.a` is compiled with `-ftls-model=local-exec`, for "linking Lean code
  statically, i.e. not against `leanshared`" ([runtime/CMakeLists.txt][tls]). Linking it
  with `-shared` fails with `R_X86_64_TPOFF32 ... cannot be used with -shared`
  (**measured**). `master` still has the flag ([CMakeLists.txt][tlsmaster]).
- The build also creates a `leanrt_initial-exec` variant ([same file][tls]); it is not in
  the release (**measured**). So a self-contained library needs a runtime built from
  source, or a different runtime (**inferred**, not tried).

**Platforms** ([manual][plat]). Tier 1: Linux x86-64 (glibc 2.26+) and aarch64 (glibc
2.27+), macOS 14+ on Apple Silicon, Windows x86-64. Tier 2 (released, untested): macOS
x86-64. musl is not listed, so Alpine images are unsupported (**inferred**).

## 2. WASM

**Official status: not supported.** WASM is not in the platform list ([manual][plat]).
The CI job is commented out at v4.37.1 ([ci.yml][ci]) and on `master` ([ci.yml][cimaster]).
The last release with a `linux_wasm32` archive is v4.15.0 (January 2025); "nothing upstream
has built Lean for WebAssembly" since, and the build on master "currently fails"
([RFC #16134][i16134], open). The RFC proposes a test-only job that would not ship an
archive.

**How it is done.** CMake still has an Emscripten branch, with `-fwasm-exceptions -pthread`
([src/CMakeLists.txt][emcc]). The in-tree instructions are for an
old web editor ([emscripten.md][emdoc]). Projects compile the C files Lean emits together with
a runtime for a WASM target.

**Working projects** (their own claims, not verified here):
- [Lasm][lasm]: programs for Node, browsers and WASI, tested in CI on each. Pinned to Lean
  4.35.0 exactly. Reports a 166 KiB `program.wasm` (brotli) for an example app, at least
  512 MB of memory on Node, and about 10,000 stack frames on edge, browser and WASI targets
  against about 13 million natively.
- [lean-rfcs][leanrfcs]: decision procedures compiled with wasi-sdk and a 159-line
  replacement runtime. The closest in shape to a lexer check.
- [lungo][lungo]: packages for Python, TypeScript, C and others from Lean code, on a Rust
  port of Lean's runtime.

**Known risk.** wasm32 is a 32-bit target that upstream does not test. Until October 2026,
`String.ofList s.toList` read out of bounds on every 32-bit target ([#15530][i15530]).
nonject's core works on `List Char`, so it needs exactly these functions.

## 3. Runtime

**Size** (**measured**, Linux x86-64):

| What | Size | Stripped |
|---|---|---|
| `libleanshared.so` from the release | 258 MB | 183 MB |
| nonject library with all building blocks, needs the file above | 1.7 MB | 0.8 MB |
| Statically linked program, one trivial function | 6.1 MB | 4.3 MB (1.5 MB gzip) |
| The same with the PostgreSQL/MySQL/SQLite lexers, without `import Lean` | 12.6 MB | 9.4 MB (3.5 MB gzip) |
| The same as nonject is today | 137 MB | 93 MB (35 MB gzip) |

The static rows are executables, because the shared form does not link (section 1).

**nonject pulls in the `Lean` package.** Every SQL, shell, HTML, JSON, JavaScript, URL and
srcset block imports `Nonject/Fmt/Literal.lean`, which has `import Lean`. The compiler then
emits a call to `lean_initialize`, which initialises all of `Lean`, in every module that
transitively uses it; other modules only call `lean_initialize_runtime_module`
([EmitC.lean][emitc], [init.cpp][init]). `Literal.lean` is the only such import on that
path, and it is needed only at compile time. A copy of the SQL block without it built and
lexed the same test query (**measured**).

**Initialisation.** The host calls `initialize_<package>_<Module>(1)` and then
`lean_io_mark_end_initialization()`, once, before any other call. Module initialisers are
idempotent but "not thread-safe" ([manual, FFI][ffi]). They evaluate all constants of the
module, here the state tables. **Measured** in a Python process: 4 ms and 41 MB resident
memory (SQL blocks, no `Lean`), 30 ms and 112 MB (SQL blocks as they are), 94 ms and 129 MB
(all blocks). Private memory was 13, 17 and 34 MB.

**Threads.**
- A thread not created by Lean must call `lean_initialize_thread()` and should call
  `lean_finalize_thread()` ([manual, FFI][ffi]). A source comment says that running without
  the first is "correct, but slow" ([alloc_tls.h][alloctls]); the manual is stricter.
- Initialisation always starts a libuv event-loop thread ([libuv.cpp][libuv],
  [event_loop.cpp][evloop]). Lean's threads reserve 1 GiB of address space each by default
  ([thread.cpp][thread]). With `ulimit -v 700000` initialisation aborted with "failed to
  create thread" (**measured**).

**Fork.** After a fork only the calling thread exists in the child, so the event-loop
thread is gone. It holds its lock while it waits for events ([event_loop.cpp][evrun]), so
timers and sockets in the child can block forever (**inferred**). Pure code does not touch
that lock: 50 of 50 forked children lexed 1000 texts each (**measured**, Linux with glibc
only). Python warns that mixing threads and `fork()` "has never been safe" on POSIX
([Python `os.fork`][pyfork]).

**Memory.** Values are reference counted. Exported functions own their arguments
([manual, FFI][ffi]); the caller must release results. Strings created per call avoid
sharing objects between threads.

**Failures.**

| Event | Effect on the host |
|---|---|
| `panic!`, `arr[i]!` out of bounds | Message on stderr, then the call **continues with a default value**. Ends the process only with `LEAN_ABORT_ON_PANIC` or `lean_set_exit_on_panic(true)` ([object.cpp][panic]; **measured**) |
| Out of memory, internal error | `exit(1)` for the whole process ([object.cpp][ipanic]) |
| Stack overflow, main thread | Message and `abort()` ([stack_overflow.cpp][so]); SIGABRT **measured** |
| Stack overflow, foreign thread | SIGSEGV **measured** |

None of these is an exception the host can catch. Lean also installs handlers for SIGSEGV
and SIGBUS if the process has none ([stack_overflow.cpp][so]). Lexing a 10 MB string
literal did not overflow an 8 MB stack (**measured**); `render` and the guards were not
tested this way. In nonject's core, `[i]!` occurs only in `Desc.explore` and in the regex
construction in `Fmt/Blocks.lean`.

## 4. Call mechanism per language

Much of `lean.h` is `static inline`, which `dlopen`-style FFIs cannot call. So a small C
shim is needed that takes a pointer and a length (**inferred**; the measurements used one).

**PHP**
- FFI extension: `ffi.enable` is `INI_SYSTEM` and defaults to `"preload"`, which allows FFI
  only in the CLI and in preloaded files ([PHP manual][phpffi]). FPM therefore needs either
  `ffi.enable=true`, which opens FFI to all PHP code, or opcache preloading, which is not
  available on Windows ([PHP manual][phppre]).
- A native extension avoids `ffi.enable` (**inferred**).
- Preloading runs "once at server startup" ([PHP manual][phppre]), so before FPM forks its
  workers. Initialising Lean there loses the event-loop thread in every worker; doing it in
  each worker costs the start-up time once per worker (**inferred**).
- PHP 8.3 CLI loaded the library through FFI (**measured**; FPM not tested).

**Java**
- Foreign Function & Memory API: final since JDK 22 ([JEP 454][jep454]). Before that, JNI.
- Both are being restricted: since JDK 24, loading or linking native code without
  `--enable-native-access` warns, and a future release will throw ([JEP 472][jep472]).
- Native failures "can lead to ... JVM crashes" and do not raise exceptions
  ([JEP 472][jep472]). Every Java thread that calls Lean is a foreign thread (section 3).

**Node**
- Node-API addon: ABI stable across Node versions; may be called "concurrently from
  multiple threads" when workers are used ([Node-API][napi]).
- `node:ffi`: added in v26.1.0, "Stability: 1 - Experimental" ([Node docs][nodeffi]).
- WASM: runs in process without native code, under the limits of section 2. `node:wasi` is
  experimental ([Node docs][nodewasi]).

**Python**
- `ctypes` needs no compiler at install time and releases the GIL during calls
  ([Python docs][ctypes]), so calls run in parallel. cffi or a C extension also work, WASM
  only with a third-party engine (**inferred**).
- gunicorn forks its workers; `preload_app`, off by default, loads the application before
  the fork ([gunicorn config][guni]). With it, importing a module that initialises Lean
  happens before the fork.

## 5. Strings at the boundary

**Representation.** A Lean `String` is a byte array with a proof that it is valid UTF-8
([manual, Strings][strings]). At run time it holds the byte size including a final NUL, the
capacity, the number of characters and the bytes ([lean.h][lstr]). Compiled code relies on
validity without checking it again.

**Constructors** ([object.cpp][mkstr]):

| Function | Length | UTF-8 |
|---|---|---|
| `lean_mk_string(s)` | up to the first NUL | checked, invalid parts **replaced** by U+FFFD |
| `lean_mk_string_from_bytes(s, n)` | given | checked, invalid parts **replaced** by U+FFFD |
| `lean_mk_string_from_bytes_unchecked(s, n)` | given | not checked |
| `lean_mk_string_unchecked(s, n, len)` | given | not checked, trusts the character count too |
| `lean_mk_ascii_string_unchecked(s)` | up to the first NUL | not checked |

No constructor reports an error. A rejecting check exists in Lean: `String.fromUTF8?` takes
a `ByteArray` and returns `none` if it is invalid ([Basic.lean][fromutf8]). Its compiled
form calls the C++ function `lean_string_validate_utf8` ([Basic.lean][validate]).

**What goes wrong** (**measured** by a round trip through `List Char`):

| Input bytes | Constructor | Lean sees |
|---|---|---|
| `61 ff 62` | checked | `61 ef bf bd 62` |
| `61 ff 62` | unchecked | `61 62`: the byte disappears |
| `61 ed a0 80 62` (encoded surrogate) | unchecked | `61 41 62`: it becomes `A` |
| `61 00 62` | `lean_mk_string` | `61`: the rest is lost |

`A` is the runtime's default character ([lean.h][defchar]). In all four cases the proof
speaks about a text the sink does not get.

**What the languages deliver**
- **PHP:** strings are arbitrary bytes, NUL included ([PHP manual][phpstr]).
- **Java:** `getBytes(UTF_8)` replaces what it cannot encode ([String][jstring]); a lone
  surrogate became `?` (**measured**). `CharsetEncoder.encode` threw instead
  (**measured**). JNI's `GetStringUTFChars` gives *modified* UTF-8: NUL is two bytes and
  characters above U+FFFF are two encoded surrogates ([JNI spec][jniutf]), so it is
  invalid UTF-8 even for ordinary emoji.
- **JavaScript:** strings are 16-bit units and may be ill-formed ([ECMAScript][es]).
  `Buffer.from` and `TextEncoder` replace a lone surrogate by U+FFFD (**measured**);
  `isWellFormed()` detects it. `node:ffi` passes strings NUL-terminated
  ([Node docs][nodeffi]).
- **Python:** encoding a lone surrogate as UTF-8 raises an error by default, but passes with
  `surrogatepass` ([codecs][pycodecs]). `surrogateescape` creates such strings from
  undecodable bytes.

**Required of the boundary** (**inferred**)
1. Pass a pointer and a length, never a NUL-terminated string.
2. Convert strictly in the host, and reject instead of replacing.
3. Validate again on the Lean side and return an error, for example with a `ByteArray` and
   `String.fromUTF8?`. Do not use `lean_mk_string*` on host data.
4. Give the sink exactly the bytes that Lean returned (W3) or checked (W4). A second
   conversion, such as a driver encoding a host string for a non-UTF-8 connection, breaks
   the link.

## 6. Trusted base

**What the attributes mean**
- `implemented_by`: compiled code calls another function. It "is not checked to be
  equivalent" ([ImplementedByAttr.lean][implby]).
- `extern`: compiled code calls a C symbol, also unchecked ([manual, FFI][ffi]).
- `csimp`: a replacement with a theorem `@f = @g` ([CSimpAttr.lean][csimp]). It adds no
  trust beyond the kernel and the compiler applying it.

**nonject's own uses.** There are 14 `implemented_by`, and no `extern`, `csimp` or
`export`.

| Where | Replaced by | In the executed core? |
|---|---|---|
| 11 building blocks in `Fmt/Blocks/`: `Sql` (3), `Url` (3), `Json`, `Html`, `Shell`, `JavaScript`, `Srcset` | the literal state table → the builder that produced it (`...Built`) | yes, for lexing |
| `Fmt/Build.lean`, `build` | `List.idxOf` → a hash map (`buildFast`) | yes, runs at initialisation |
| `Check/Eval.lean` (2) | opaque evaluation helpers | no, only `lake exe check` |

So the theorems speak about the literal tables and the executed lexer runs the built ones.
No theorem connects them. The argument is that the literal was produced by the same builder
at compile time (`Fmt/Literal.lean`, design.md §10). The equality is an ordinary
proposition, so a proof or a kernel check of it, or compiling the literal, would remove
this item (**inferred**; cost not established).

**From Lean itself.** `Nat`, `Array` and `String` operations have C or C++ versions, for
example `Nat.add` and `String.ofList` ([Prelude.lean][prelude]). List operations use
`csimp` theorems from the standard library ([List/Impl.lean][listimpl]). The compiler that
produces the C code and the C compiler are not verified.

**What `check --kernel` covers.** The kernel evaluates `s.verdict.isProved` from the
definitions, so for that verdict `implemented_by`, `extern` and the compiler drop out
(`Check/Kernel.lean`). It runs nothing of the later program.

| | Trusted for the verdict, with `--kernel` | Trusted in the executed core |
|---|---|---|
| Kernel, axioms, block = real system | yes | yes, for the statement it relies on |
| Lean compiler, C compiler, runtime | no | **yes** |
| `implemented_by`, `extern` | no | **yes** |
| Boundary code, string conversion, build and packaging | no | **yes** |

## Consequences for W3 and W4

Facts and constraints only; the choice belongs to issue #42.

**Both**
- Same library, start-up, fork and crash behaviour. A `panic!` in the core gives a wrong
  value instead of an error unless exit on panic is set.
- Removing `import Lean` from the run-time path decides whether the static size is about 9
  or 93 MB. It does not help while `libleanshared.so` must be shipped.
- One build per platform. For WASM and unlisted platforms the project itself would maintain
  and test the runtime.
- Neither removes the trust in Lean's compiler and runtime in production.

**W3 (the core builds the text)**
- Runs `SiteSpec.plainText` and the guards, not the lexer tables, so the 11 block
  replacements do not affect the text (from reading `Fmt/Spec.lean`).
- (R) holds only for accepted values, so the core must check them at run time. `accB` is a
  decidable check with a soundness theorem (`Fmt/Spec.lean`).
- A replaced character in a *value* gives a safe text with changed data. It is a
  correctness problem, not an injection, as long as the sink gets Lean's bytes.

**W4 (the core checks the finished text)**
- Runs the lexer, so the block replacements are in the executed core.
- Validation is security-critical here: the sink gets the host's bytes, not Lean's. If Lean
  replaced or dropped bytes, it approved a different text.
- The cost grows with the text: 13 µs for 100 bytes, 88 µs for 1000, 0.8 ms for 10,000 and
  about 1 s for 10 MB (**measured**, PostgreSQL lexer without the comparison). A size limit
  bounds it.
- A false rejection is possible where a building block does not support valid text; the
  lexers fail closed by design.

## Not established

- Behaviour under PHP-FPM, gunicorn, the JVM and Node workers: only Python and PHP CLI were
  run. Also not tested: macOS, Windows, aarch64.
- Whether a runtime rebuilt with `initial-exec` gives a working self-contained library, and
  its size.
- Whether nonject itself compiles to WASM and runs there correctly.
- Whether Lean's allocator is safe after a fork while other threads run.
- `libleanshared.so` exports unwinder symbols that broke C++ exceptions in other libraries
  ([#15112][i15112], open). Whether this affects PHP, Node or JVM extensions is unknown.
- How stable the C interface was between releases. `master` already changed how the process
  exits after an internal error ([object.cpp][objmaster]).

## Measurements

Linux x86-64, glibc 2.39, 4 cores, release archive `lean-4.37.1-linux.tar.zst`, nonject at
`aed441e`. Throwaway files, not kept. Lean's files were read from the source archive of the
tag, Lean issues only as their opening text (not the comments).

- Sizes: `ls -l`, `strip`, `gzip -9`. Static programs: `leanc -O3 -o x shim.o main.o *.o`
  from the C files of `lake build`. "Without `import Lean`": a copy of
  `Fmt/Blocks/Sql.lean` with `def postgres := postgresBuilt` (same for MySQL and SQLite).
- Refused link: `leanc -shared ... -lleancpp -lLean -lStd -lInit -lleanrt ...`.
- Library in a host: `leanc -shared -o x.so *.o -lleanshared -lInit_shared`, loaded with
  Python 3.13 `ctypes` and PHP 8.3 `FFI::cdef`. Memory from `/proc/self/smaps_rollup`,
  threads from `/proc/self/task`, handlers from `/proc/self/status`.
- Stack overflow: a non-tail-recursive function called with 10^8.
- Host conversions: Node 22.24, OpenJDK 21, Python 3.13.

[ffi]: https://lean-lang.org/doc/reference/4.37.1/Run-Time-Code/Foreign-Function-Interface/
[lake]: https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Lake/
[plat]: https://lean-lang.org/doc/reference/4.37.1/platforms/
[strings]: https://lean-lang.org/doc/reference/4.37.1/Basic-Types/Strings/
[rffi]: https://github.com/leanprover/lean4/tree/v4.37.1/tests/lake/examples/reverse-ffi
[rffimake]: https://github.com/leanprover/lean4/blob/v4.37.1/tests/lake/examples/reverse-ffi/Makefile
[tls]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/CMakeLists.txt#L108-L118
[tlsmaster]: https://github.com/leanprover/lean4/blob/master/src/runtime/CMakeLists.txt
[ci]: https://github.com/leanprover/lean4/blob/v4.37.1/.github/workflows/ci.yml#L434-L447
[cimaster]: https://github.com/leanprover/lean4/blob/master/.github/workflows/ci.yml
[emcc]: https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt#L160-L172
[emdoc]: https://github.com/leanprover/lean4/blob/v4.37.1/doc/make/emscripten.md
[emitc]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Compiler/LCNF/EmitC.lean#L1023-L1037
[init]: https://github.com/leanprover/lean4/blob/v4.37.1/src/initialize/init.cpp
[alloctls]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/alloc_tls.h#L17-L30
[libuv]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/libuv.cpp#L18-L25
[evloop]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/uv/event_loop.cpp#L25-L33
[evrun]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/uv/event_loop.cpp#L66-L87
[thread]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/thread.cpp#L25-L31
[panic]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/object.cpp#L187-L207
[ipanic]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/object.cpp#L93-L101
[objmaster]: https://github.com/leanprover/lean4/blob/master/src/runtime/object.cpp
[so]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/stack_overflow.cpp#L71-L118
[mkstr]: https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/object.cpp#L2118-L2162
[lstr]: https://github.com/leanprover/lean4/blob/v4.37.1/src/include/lean/lean.h#L239-L245
[defchar]: https://github.com/leanprover/lean4/blob/v4.37.1/src/include/lean/lean.h#L1443-L1444
[fromutf8]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Data/String/Basic.lean#L181-L186
[validate]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Data/String/Basic.lean#L88
[implby]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Compiler/ImplementedByAttr.lean#L15-L44
[csimp]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Compiler/CSimpAttr.lean#L95-L105
[prelude]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L3716
[listimpl]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Data/List/Impl.lean
[i5829]: https://github.com/leanprover/lean4/issues/5829
[i16134]: https://github.com/leanprover/lean4/issues/16134
[i15530]: https://github.com/leanprover/lean4/issues/15530
[i15112]: https://github.com/leanprover/lean4/issues/15112
[lasm]: https://github.com/Millillion/lasm
[leanrfcs]: https://github.com/alpha-omega-security/lean-rfcs
[lungo]: https://github.com/machinefabric/lungo-rs
[phpffi]: https://www.php.net/manual/en/ffi.configuration.php
[phppre]: https://www.php.net/manual/en/opcache.preloading.php
[phpstr]: https://www.php.net/manual/en/language.types.string.php#language.types.string.details
[jep454]: https://openjdk.org/jeps/454
[jep472]: https://openjdk.org/jeps/472
[jstring]: https://docs.oracle.com/en/java/javase/25/docs/api/java.base/java/lang/String.html
[jniutf]: https://docs.oracle.com/en/java/javase/21/docs/specs/jni/types.html#modified-utf-8-strings
[napi]: https://nodejs.org/api/n-api.html
[nodeffi]: https://nodejs.org/api/ffi.html
[nodewasi]: https://nodejs.org/api/wasi.html
[es]: https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-string-type
[ctypes]: https://docs.python.org/3/library/ctypes.html
[pyfork]: https://docs.python.org/3/library/os.html#os.fork
[pycodecs]: https://docs.python.org/3/library/codecs.html#error-handlers
[guni]: https://github.com/benoitc/gunicorn/blob/23.0.0/gunicorn/config.py#L1005-L1019
