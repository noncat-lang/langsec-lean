#!/usr/bin/env bash
# Integration test: uses LangSec from another Lake project (tests/consumer), the way
# another repository would, and checks the verdicts and differential tests for its
# Python, Java and TypeScript code (SQL), and for Java code that builds HTML with +.
# The HTML counterexamples are replayed through the real Java methods and parsed
# with html5lib.
set -uo pipefail
cd "$(dirname "$0")/../tests/consumer"
fail=0

lake build --wfail >/dev/null || { echo "FAIL lake build in tests/consumer"; lake build --wfail; exit 1; }

check() {
  local module=$1 expected=$2
  local out
  out=$(lake exe check --json "$module" || true)
  python3 - "$module" "$expected" "$out" <<'PY' || fail=1
import json, sys
module, expected, out = sys.argv[1], json.loads(sys.argv[2]), json.loads(sys.argv[3])
got = {r["decl"].split(".")[-1]: r["status"] for r in out}
if got != expected:
    print(f"FAIL check {module}: {got}, expected {expected}")
    sys.exit(1)
PY
}

check Consumer.Python '{"findCustomer": "proved", "listOrders": "proved", "findOrderByRef": "counterexample"}'
check Consumer.Java '{"findByCustomer": "proved", "findById": "proved", "findByStatus": "counterexample"}'
check Consumer.JavaHtml '{"greeting": "proved", "profileLink": "proved", "bio": "counterexample", "status": "counterexample", "avatar": "not-proved", "homepage": "not-proved"}'
check Consumer.TypeScript '{"findByAuthor": "proved", "listBooks": "proved", "searchByTitle": "proved", "sortBooks": "not-proved"}'

java_build=$(mktemp -d)
javac -d "$java_build" java/*.java || { echo "FAIL javac"; exit 1; }

expect() {
  local want=$1 module=$2 decl=$3; shift 3
  lake exe difftest --max-mismatches 1 "$module" "$decl" 0 -- "$@" >/dev/null 2>&1
  local got=$?
  if [ "$got" -ne "$want" ]; then
    echo "FAIL difftest $decl: exit $got, expected $want"
    fail=1
  fi
}

expect 0 Consumer.Python Consumer.Python.findCustomer python3 python/adapter.py escape_literal
expect 0 Consumer.Python Consumer.Python.listOrders python3 python/adapter.py is_page_number
expect 0 Consumer.Java Consumer.Java.findByCustomer java -cp "$java_build" Adapter escapeMysql
expect 0 Consumer.Java Consumer.Java.findById java -cp "$java_build" Adapter isOrderId
expect 0 Consumer.JavaHtml Consumer.JavaHtml.greeting java -cp "$java_build" Adapter escapeHtml
expect 0 Consumer.JavaHtml Consumer.JavaHtml.profileLink java -cp "$java_build" Adapter escapeHtml
expect 0 Consumer.JavaHtml Consumer.JavaHtml.status java -cp "$java_build" Adapter escapeText

# Each HTML counterexample, rendered by the real Java method, must give the text
# lake exe check reports, and html5lib must see other elements or attributes in it
# than with a harmless value.
html_check=$(lake exe check --json Consumer.JavaHtml || true)
python3 - "$java_build" "$html_check" <<'PY' || fail=1
import json, subprocess, sys
import html5lib

java_build, reports = sys.argv[1], json.loads(sys.argv[2])

def render(method, value):
    out = subprocess.run(["java", "-cp", java_build, "Adapter", method],
                         input=json.dumps({"input": value}) + "\n", capture_output=True,
                         text=True, check=True).stdout
    return json.loads(out)["output"]

def shape(html):
    frag = html5lib.parseFragment(html, namespaceHTMLElements=False)
    return [(e.tag, sorted(e.attrib)) for e in frag.iter()]

ces = [r for r in reports if r["status"] == "counterexample"]
if len(ces) != 2:
    print(f"FAIL html replay: expected 2 counterexamples, got {len(ces)}")
    sys.exit(1)
for r in ces:
    method = r["decl"].split(".")[-1]
    html = render(method, r["value"])
    if html != r["query"]:
        print(f"FAIL html replay {method}: Java gives {html!r}, check reports {r['query']!r}")
        sys.exit(1)
    if shape(html) == shape(render(method, "x")):
        print(f"FAIL html replay {method}: html5lib sees no injection in {html!r}")
        sys.exit(1)
PY

ts="node --experimental-strip-types typescript/adapter.ts"
expect 0 Consumer.TypeScript Consumer.TypeScript.findByAuthor $ts escapeString
expect 0 Consumer.TypeScript Consumer.TypeScript.listBooks $ts isPageSize
expect 0 Consumer.TypeScript Consumer.TypeScript.searchByTitle $ts escapeString

rm -rf "$java_build"
[ "$fail" -eq 0 ] && echo "consumer: all outcomes as expected"
exit "$fail"
