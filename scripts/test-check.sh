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
    "LangSec.Examples.sortByColumn": "not-proved",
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

echo "check: all tests passed"
