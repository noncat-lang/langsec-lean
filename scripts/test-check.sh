#!/usr/bin/env bash
# Tests `lake exe check`: the verdicts on the example specifications, and the
# rejection of a specification that uses `sorry`.
set -euo pipefail
cd "$(dirname "$0")/.."

out=$(lake exe check --json Nonject.Examples.Specs || true)
python3 - "$out" <<'PY'
import json, re, sys
reports = {r["decl"]: r for r in json.loads(sys.argv[1])}
expected = {
    "Nonject.Examples.userLookupPostgres": "proved",
    "Nonject.Examples.userLookupMysqlEscaped": "proved",
    "Nonject.Examples.userLookupMysql": "counterexample",
    "Nonject.Examples.orderByIdRaw": "counterexample",
    "Nonject.Examples.nameSearchRaw": "counterexample",
    "Nonject.Examples.likeSearch": "proved",
    # The value after ORDER BY is an identifier; quote doubling leaves 1 OR 1=1 alone.
    "Nonject.Examples.sortByColumn": "counterexample",
    "Nonject.Examples.orderByIdInt": "proved",
    "Nonject.Examples.orderByIdIntMysql": "proved",
    "Nonject.Examples.priceMinusInt": "counterexample",
    "Nonject.Examples.limitInt": "counterexample",
    "Nonject.Examples.castInt": "counterexample",
    "Nonject.Examples.userLookupSqlite": "proved",
    "Nonject.Examples.userLookupSqliteBackslash": "counterexample",
    "Nonject.Examples.tableNameBracket": "counterexample",
}
# Integers only: the counterexample is a negative number, not an injected OR.
integers = {"Nonject.Examples.priceMinusInt", "Nonject.Examples.limitInt", "Nonject.Examples.castInt"}
ok = True
for decl, status in expected.items():
    got = reports.get(decl, {}).get("status")
    if got != status:
        print(f"FAIL {decl}: expected {status}, got {got}")
        ok = False
for decl, r in reports.items():
    if decl in integers:
        if not re.fullmatch(r"-[0-9]+", r.get("value", "")):
            print(f"FAIL {decl}: expected a negative integer, got {r.get('value')}")
            ok = False
    elif decl == "Nonject.Examples.tableNameBracket":
        if "]" not in r.get("value", ""):
            print(f"FAIL {decl}: expected a value with ], got {r.get('value')}")
            ok = False
    elif r["status"] == "counterexample" and " OR " not in r["query"]:
        print(f"FAIL {decl}: counterexample does not inject OR: {r['query']}")
        ok = False
if set(reports) != set(expected):
    print(f"FAIL unexpected sites: {set(reports) ^ set(expected)}")
    ok = False
sys.exit(0 if ok else 1)
PY

check_module() {
  local module=$1 expected=$2
  local out
  out=$(lake exe check --json "$module" || true)
  python3 - "$module" "$expected" "$out" <<'PY'
import json, sys
module, expected, out = sys.argv[1], json.loads(sys.argv[2]), json.loads(sys.argv[3])
got = {r["decl"].split(".")[-1]: r["status"] for r in out}
if got != expected:
    print(f"FAIL check {module}: {got}, expected {expected}")
    sys.exit(1)
PY
}

check_module Nonject.Examples.ShellSpecs '{"convertShlex": "proved", "grepSingleQuoted": "proved",
  "echoDoubleQuoted": "proved", "pingRaw": "counterexample", "rmTableUnquoted": "counterexample",
  "dqWithoutDollar": "counterexample", "commandFromValue": "counterexample"}'
check_module Nonject.Examples.HtmlSpecs '{"greeting": "proved", "profileLink": "proved",
  "imgAltNoQuote": "counterexample", "commentRaw": "counterexample", "linkFullUrl": "not-proved",
  "onclickHandler": "not-proved", "scriptString": "not-proved"}'
check_module Nonject.Examples.JsonSpecs '{"profileRaw": "counterexample",
  "profileQuoteOnly": "counterexample", "profileEscaped": "proved", "profileDumps": "proved",
  "profileDumpsAscii": "proved",
  "tagsStringify": "proved", "orderRaw": "counterexample", "orderDigits": "counterexample",
  "orderInteger": "proved", "nestedWrongDepth": "not-proved"}'
check_module Nonject.Examples.PhpSpecs '{"titleAttribute": "proved",
  "titleAttributeCompat": "counterexample", "titleStripTags": "counterexample",
  "orderById": "proved", "orderByIdAfterNumber": "counterexample",
  "nameAddslashesMysql": "proved", "nameAddslashesPostgres": "counterexample",
  "nameQuotePostgres": "proved", "nameQuoteSqlite": "proved",
  "grepArg": "proved", "grepCmd": "counterexample", "csvRow": "proved",
  "csvOneField": "counterexample", "keyValue": "proved", "tagList": "proved",
  "dataAttribute": "proved", "searchLink": "proved"}'
check_module Nonject.Examples.JavaScriptSpecs '{"scriptJsonEncode": "counterexample",
  "scriptJsonEncodeHexTag": "proved", "scriptStringify": "counterexample",
  "scriptHtmlEscape": "counterexample", "scriptId": "proved", "scriptList": "proved",
  "scriptSpringEscape": "proved", "onclickSpringEscape": "counterexample",
  "jsonScript": "proved", "onclickJsonEncode": "proved", "onclickHtmlEscape": "counterexample",
  "callbackName": "not-proved"}'
check_module Nonject.Examples.UrlSpecs '{"searchLink": "proved",
  "userLinkHtmlOnly": "counterexample", "fileLinkQuote": "counterexample",
  "userLinkComponent": "counterexample", "userLinkId": "proved", "imageLink": "proved",
  "nextParamEncodeUri": "counterexample", "homepageRaw": "counterexample",
  "apiRequest": "proved", "apiRequestJava": "proved", "scriptUrl": "no-contract",
  "backendFileQuote": "counterexample", "backendFileId": "proved",
  "servletImageSpring": "counterexample", "servletImageComponent": "proved",
  "imageSrcset": "proved", "imageSrcsetEncodeUri": "counterexample"}'

lake build CheckFixtures.Sorry >/dev/null 2>&1 || true
out=$(lake exe check --json CheckFixtures.Sorry || true)
python3 - "$out" <<'PY'
import json, sys
reports = json.loads(sys.argv[1])
assert len(reports) == 1, reports
r = reports[0]
assert r["status"] == "rejected", r
assert "sorryAx" in r["axioms"], r
PY

lake build CheckFixtures.ShellSorry >/dev/null 2>&1 || true
out=$(lake exe check --json CheckFixtures.ShellSorry || true)
python3 - "$out" <<'PY'
import json, sys
reports = json.loads(sys.argv[1])
assert len(reports) == 1, reports
r = reports[0]
assert r["status"] == "rejected", r
assert r["dialect"] == "sh -c command line", r
assert "sorryAx" in r["axioms"], r
PY

# --kernel: proved sites and counterexamples are confirmed by the kernel, with a
# theorem to keep.
out=$(lake exe check --json --kernel Nonject.Examples.AdHoc || true)
python3 - "$out" <<'PY'
import json, sys
reports = json.loads(sys.argv[1])
proved = [r for r in reports if r["status"] == "proved"]
assert len(proved) == 12, [r["decl"] for r in proved]
for r in reports:
    checked = r["status"] in ("proved", "counterexample")
    assert (r.get("kernel") == "checked") == checked, r
    if checked:
        thm = "sound_of_isProved" if r["status"] == "proved" else "not_sound_of_refutes"
        assert thm in r["theorem"], r
    if r["status"] == "counterexample":
        assert r["refutes"] == "Sound", r
# A lossy guard: the report says which characters are dropped.
r = next(r for r in reports if r["decl"].endswith(".downloadDropControls"))
assert "hole 0 is lossy: '\\x00', '\\x01', '\\x02' and 30 more dropped" in r["note"], r
# A guard that rewrites a text first: the report says so.
out = {r["decl"].split(".")[-1]: r for r in reports}
assert out["sseDataNewlineOnly"]["status"] == "counterexample", out["sseDataNewlineOnly"]
PY
# A counterexample of an inner site: the theorem is about the inner site.
out=$(lake exe check --json --kernel Nonject.Examples.UrlSpecs || true)
python3 - "$out" <<'PY'
import json, sys
rs = {r["decl"]: r for r in json.loads(sys.argv[1])}
r = rs["Nonject.Examples.userLinkComponent"]
assert r["status"] == "counterexample" and r["kernel"] == "checked" and r["path"] == [0], r
assert "not_sound_at _ [0]" in r["theorem"] and '".."' in r["theorem"], r
# A srcset whose URLs are nested sites written as they are: proved, and its
# counterexample's value is a text the URL's site writes.
assert rs["Nonject.Examples.imageSrcset"]["kernel"] == "checked", rs["Nonject.Examples.imageSrcset"]
r = rs["Nonject.Examples.imageSrcsetEncodeUri"]
assert r["kernel"] == "checked" and r["path"] == [0] and '"/img/x%20,"' in r["theorem"], r
PY

# Counterexamples that show only in what the consumer's parser makes of the tokens
# (normalize): the kernel refutes SoundNorm, not (R), and the report says so.
out=$(lake exe check --json --kernel NonjectTest.Fmt.Refute || true)
python3 - "$out" <<'PY'
import json, sys
rs = {r["decl"].split(".")[-1]: r for r in json.loads(sys.argv[1])}
for d, path, thm in [("lastCell", [], "not_soundNorm_of_refutes _"),
                     ("rowAttribute", [0], "not_soundNorm_at _ [0]")]:
    r = rs[d]
    assert r["status"] == "counterexample" and r["kernel"] == "checked", r
    assert r["refutes"] == "SoundNorm" and r["path"] == path and thm in r["theorem"], r
# Proved is about the tokens before normalize.
assert rs["firstCell"]["status"] == "proved" and rs["firstCell"]["kernel"] == "checked", rs
PY

# Guards whose compiled code (implemented_by) is not their definition: proved and a
# counterexample without --kernel, neither confirmed with it.
lake build CheckFixtures.KernelMismatch >/dev/null
out=$(lake exe check --json CheckFixtures.KernelMismatch || true)
python3 - "$out" <<'PY'
import json, sys
r = {r["decl"]: r for r in json.loads(sys.argv[1])}
assert r["kernelMismatch"]["status"] == "proved" and "kernel" not in r["kernelMismatch"], r
assert r["kernelMismatchCx"]["status"] == "counterexample", r
PY
if lake exe check --kernel CheckFixtures.KernelMismatch >/dev/null; then
  echo "FAIL check --kernel: exit code 0 for sites the kernel does not confirm"
  exit 1
fi
out=$(lake exe check --json --kernel CheckFixtures.KernelMismatch || true)
python3 - "$out" <<'PY'
import json, sys
r = {r["decl"]: r for r in json.loads(sys.argv[1])}
for d, what in [("kernelMismatch", "the verdict"), ("kernelMismatchCx", "the counterexample")]:
    assert r[d]["status"] == "not-proved" and r[d]["kernel"] == "failed", r[d]
    assert r[d]["reason"].startswith(f"the kernel did not confirm {what}"), r[d]
PY

# An unknown option is a usage error.
set +e
lake exe check --kernal Nonject.Examples.AdHoc >/dev/null 2>&1
code=$?
set -e
if [ "$code" != 2 ]; then
  echo "FAIL check: unknown option gave exit code $code, expected 2"
  exit 1
fi

echo "check: all tests passed"
