#!/usr/bin/env bash
# Runs the demos in examples/ and checks every expected outcome: the verdicts of
# lake exe check, and which differential tests pass.
set -uo pipefail
cd "$(dirname "$0")/.."
fail=0

lake build Demo >/dev/null || { echo "FAIL lake build Demo"; exit 1; }

# Verdicts.
for lang in Python Java TypeScript Php; do
  out=$(lake exe check --json "Demo.$lang" || true)
  python3 - "$lang" "$out" <<'PY' || fail=1
import json, sys
lang, reports = sys.argv[1], {r["decl"].split(".")[-1]: r["status"] for r in json.loads(sys.argv[2])}
expected = {
    "findUserByName": "proved",
    "findUserByNameMysql": "counterexample",
    "findOrder": "counterexample",
    "findOrderChecked": "proved",
}
if lang == "TypeScript":
    expected["findUserByEmailMysql"] = "proved"
if lang == "Php":
    expected["findOrderCast"] = "proved"
if reports != expected:
    print(f"FAIL check Demo.{lang}: {reports}")
    sys.exit(1)
PY
done

# Differential tests.
java_build=$(mktemp -d)
javac -d "$java_build" examples/java/App.java examples/java/Adapter.java || { echo "FAIL javac"; exit 1; }
ts="node --experimental-strip-types examples/typescript/adapter.ts"

expect() {
  local want=$1 decl=$2; shift 2
  lake exe difftest --max-mismatches 1 Demo "$decl" 0 -- "$@" >/dev/null 2>&1
  local got=$?
  if [ "$got" -ne "$want" ]; then
    echo "FAIL difftest $decl: exit $got, expected $want"
    fail=1
  fi
}

expect 0 Demo.Python.findUserByName python3 examples/python/adapter.py escape_sql_string
expect 1 Demo.Python.findOrderChecked python3 examples/python/adapter.py is_valid_id
expect 0 Demo.Java.findUserByName java -cp "$java_build" Adapter escapeSqlString
expect 0 Demo.Java.findOrderChecked java -cp "$java_build" Adapter isValidId
expect 0 Demo.TypeScript.findUserByName $ts escapeSqlString
expect 0 Demo.TypeScript.findUserByEmailMysql $ts escapeMysqlString
expect 0 Demo.TypeScript.findOrderChecked $ts isValidId
expect 0 Demo.Php.findUserByName php examples/php/adapter.php escape_sql_string
expect 1 Demo.Php.findOrderChecked php examples/php/adapter.php is_valid_id
expect 0 Demo.Php.findOrderCast php examples/php/adapter.php int

rm -rf "$java_build"
[ "$fail" -eq 0 ] && echo "demos: all outcomes as expected"
exit "$fail"
