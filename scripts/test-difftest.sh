#!/usr/bin/env bash
# Tests `lake exe difftest` with the Python adapters in tests/difftest: the correct
# adapters must match the model, the buggy ones must be caught.
set -uo pipefail
cd "$(dirname "$0")/.."

spec="Nonject.Examples.Specs Nonject.Examples.userLookupPostgres"
fail=0

expect() {
  local want=$1 hole=$2 adapter=$3
  local spec=${4:-$spec}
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

shell="Nonject.Examples.ShellSpecs Nonject.Examples.convertShlex"
expect 0 0 shlex_quote.py "$shell"
expect 1 0 single_quotes_only.py "$shell"

html="Nonject.Examples.HtmlSpecs Nonject.Examples.greeting"
expect 0 0 html_escape.py "$html"
expect 1 0 html_escape_amp_last.py "$html"

# A hole of a design-2 site (`Nonject.Fmt.SiteSpec`).
adhoc="Nonject.Examples.AdHoc Nonject.Examples.AdHoc.pyCsvRow"
expect 0 0 csv_field.py "$adhoc"
expect 1 0 csv_field_no_doubling.py "$adhoc"

# Consumers: the real parser against its model (`--consumer`).
expect_consumer() {
  local want=$1 module=$2 decl=$3 adapter=$4
  lake exe difftest --consumer --max-mismatches 1 "$module" "$decl" -- python3 "tests/difftest/$adapter" >/dev/null
  local got=$?
  if [ "$got" -ne "$want" ]; then
    echo "FAIL $adapter (consumer $decl): exit $got, expected $want"
    fail=1
  fi
}

expect_consumer 0 Nonject.Examples.AdHoc Nonject.Examples.AdHoc.vlsReader vls_reader.py
expect_consumer 1 Nonject.Examples.AdHoc Nonject.Examples.AdHoc.vlsReader vls_reader_no_hex.py
expect_consumer 0 Nonject.Fmt.Blocks Nonject.Fmt.Blocks.Py.csvReader py_csv_reader.py

[ "$fail" -eq 0 ] && echo "difftest: all tests passed"
exit "$fail"
