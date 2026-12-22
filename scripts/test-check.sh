#!/usr/bin/env bash
# Tests `lake exe check`: the verdicts on the example specifications, and the
# rejection of a specification that uses `sorry`.
set -euo pipefail
cd "$(dirname "$0")/.."

out=$(lake exe check --json LangSec.Examples.Specs || true)
python3 - "$out" <<'PY'
import json, sys
reports = {r["decl"]: r for r in json.loads(sys.argv[1])}
expected = {
    "LangSec.Examples.userLookupPostgres": "proved",
    "LangSec.Examples.userLookupMysqlEscaped": "proved",
    "LangSec.Examples.userLookupMysql": "counterexample",
    "LangSec.Examples.orderByIdRaw": "counterexample",
    "LangSec.Examples.nameSearchRaw": "counterexample",
    "LangSec.Examples.likeSearch": "proved",
    # The value after ORDER BY is an identifier; quote doubling leaves 1 OR 1=1 alone.
    "LangSec.Examples.sortByColumn": "counterexample",
}
ok = True
for decl, status in expected.items():
    got = reports.get(decl, {}).get("status")
    if got != status:
        print(f"FAIL {decl}: expected {status}, got {got}")
        ok = False
for decl, r in reports.items():
    if r["status"] == "counterexample" and " OR " not in r["query"]:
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

check_module LangSec.Examples.ShellSpecs '{"convertShlex": "proved", "grepSingleQuoted": "proved",
  "echoDoubleQuoted": "proved", "pingRaw": "counterexample", "rmTableUnquoted": "counterexample",
  "dqWithoutDollar": "counterexample", "commandFromValue": "counterexample"}'
check_module LangSec.Examples.HtmlSpecs '{"greeting": "proved", "profileLink": "proved",
  "imgAltNoQuote": "counterexample", "commentRaw": "counterexample", "linkFullUrl": "not-proved",
  "onclickHandler": "not-proved", "scriptString": "not-proved"}'
check_module LangSec.Examples.JsonSpecs '{"profileRaw": "counterexample",
  "profileQuoteOnly": "counterexample", "profileEscaped": "proved", "profileDumps": "proved",
  "profileDumpsAscii": "proved",
  "tagsStringify": "proved", "orderRaw": "counterexample", "orderDigits": "counterexample",
  "orderInteger": "proved", "nestedWrongDepth": "not-proved"}'
check_module LangSec.Examples.UrlSpecs '{"searchLink": "proved",
  "userLinkHtmlOnly": "counterexample", "fileLinkQuote": "counterexample",
  "userLinkComponent": "counterexample", "userLinkId": "proved", "imageLink": "proved",
  "nextParamEncodeUri": "counterexample", "homepageRaw": "counterexample",
  "apiRequest": "proved", "apiRequestJava": "proved", "scriptUrl": "no-contract"}'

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

# --kernel: proved sites are confirmed by the kernel.
out=$(lake exe check --json --kernel LangSec.Examples.AdHoc || true)
python3 - "$out" <<'PY'
import json, sys
reports = json.loads(sys.argv[1])
proved = [r for r in reports if r["status"] == "proved"]
assert len(proved) == 10, [r["decl"] for r in proved]
for r in reports:
    assert (r.get("kernel") == "checked") == (r["status"] == "proved"), r
PY

# A guard whose compiled code (implemented_by) is not its definition: proved
# without --kernel, not confirmed with it.
lake build CheckFixtures.KernelMismatch >/dev/null
out=$(lake exe check --json CheckFixtures.KernelMismatch || true)
python3 - "$out" <<'PY'
import json, sys
[r] = json.loads(sys.argv[1])
assert r["status"] == "proved" and "kernel" not in r, r
PY
if lake exe check --kernel CheckFixtures.KernelMismatch >/dev/null; then
  echo "FAIL check --kernel: exit code 0 for a site the kernel does not confirm"
  exit 1
fi
out=$(lake exe check --json --kernel CheckFixtures.KernelMismatch || true)
python3 - "$out" <<'PY'
import json, sys
[r] = json.loads(sys.argv[1])
assert r["status"] == "not-proved" and r["kernel"] == "failed", r
assert r["reason"].startswith("the kernel did not confirm the verdict"), r
PY

# An unknown option is a usage error.
set +e
lake exe check --kernal LangSec.Examples.AdHoc >/dev/null 2>&1
code=$?
set -e
if [ "$code" != 2 ]; then
  echo "FAIL check: unknown option gave exit code $code, expected 2"
  exit 1
fi

echo "check: all tests passed"
