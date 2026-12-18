#!/usr/bin/env bash
# Tests `lake exe difftest` with the Python adapters in tests/difftest: the correct
# adapters must match the model, the buggy ones must be caught.
set -uo pipefail
cd "$(dirname "$0")/.."

spec="LangSec.Examples.Specs LangSec.Examples.userLookupPostgres"
fail=0

expect() {
  local want=$1 hole=$2 adapter=$3
  lake exe difftest --max-mismatches 1 $spec "$hole" -- python3 "tests/difftest/$adapter" >/dev/null
  local got=$?
  if [ "$got" -ne "$want" ]; then
    echo "FAIL $adapter (hole $hole): exit $got, expected $want"
    fail=1
  fi
}

expect 0 0 quote_doubling.py
expect 1 0 quote_doubling_first_only.py
expect 0 1 digits_regex.py
expect 1 1 digits_isdigit.py

[ "$fail" -eq 0 ] && echo "difftest: all tests passed"
exit "$fail"
