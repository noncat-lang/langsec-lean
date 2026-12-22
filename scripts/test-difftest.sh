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
expect_consumer 0 Nonject.Examples.AdHoc Nonject.Examples.AdHoc.contentDisposition content_disposition_reader.py
expect_consumer 0 Nonject.Examples.AdHoc Nonject.Examples.AdHoc.serverSentEvents sse_reader.py

# Any options and arguments: the exit code, and a text in the output.
expect_run() {
  local want=$1 text=$2; shift 2
  local out got
  out=$(lake exe difftest "$@" 2>&1)
  got=$?
  if [ "$got" -ne "$want" ] || [[ "$out" != *"$text"* ]]; then
    echo "FAIL difftest $*: exit $got, expected $want and \"$text\" in:"
    echo "$out" | tail -5
    fail=1
  fi
}

t=NonjectTest.DiffTest

# An encoder that looks at two characters is found with the default settings, for any seed.
for seed in 1 2 3 4 5; do
  expect_run 1 'MISMATCH  input "a\x0d\nb"' --seed "$seed" --max-mismatches 1000 $t $t.sseData 0 -- \
    python3 tests/difftest/sse_data.py
done

# The model that rewrites \r\n first is right.
expect_run 0 ", 0 mismatches" Nonject.Examples.AdHoc Nonject.Examples.AdHoc.sseData 0 -- \
  python3 tests/difftest/sse_data.py

# A model that accepts more than the code: a mismatch, except with --superset. A model that
# accepts less, or writes another text, stays a mismatch.
expect_run 1 "see --superset" $t $t.extract 0 -- python3 tests/difftest/word_regex.py
expect_run 0 "accepted only by the model" --superset $t $t.extract 0 -- python3 tests/difftest/word_regex.py
expect_run 1 "MISMATCH" --superset $spec 1 -- python3 tests/difftest/digits_isdigit.py
expect_run 1 "MISMATCH" --superset $spec 0 -- python3 tests/difftest/quote_doubling_first_only.py

# An encoder that drops characters.
# A record written as it is into a log line, and the check the program must make.
expect_run 0 ", 0 mismatches" --site Nonject.Examples.AdHoc Nonject.Examples.AdHoc.csvLog -- \
  python3 tests/difftest/csv_log.py
expect_run 1 "MISMATCH" --site Nonject.Examples.AdHoc Nonject.Examples.AdHoc.csvLogUnchecked -- \
  python3 tests/difftest/csv_log.py

download="Nonject.Examples.AdHoc Nonject.Examples.AdHoc.downloadDropControls 0"
expect_run 0 ", 0 mismatches" $download -- python3 tests/difftest/drop_controls.py
expect_run 1 "MISMATCH" $download -- python3 tests/difftest/drop_controls.py keep-tab

# Whole sites: the constant text and the order of the holes are compared too.
expect_run 0 ", 0 mismatches" --site --superset $t $t.extract -- python3 tests/difftest/site_extract.py
expect_run 1 "see --superset" --site $t $t.extract -- python3 tests/difftest/site_extract.py
expect_run 1 "MISMATCH" --site --superset $t $t.extractPart -- python3 tests/difftest/site_extract.py
expect_run 0 ", 0 mismatches" --site $t $t.searchLink -- python3 tests/difftest/site_search_link.py
expect_run 1 "MISMATCH" --site $t $t.searchLink -- python3 tests/difftest/site_search_link.py swapped
expect_run 1 "no text was compared" --site $t $t.nothing -- \
  python3 -uc 'import sys; [print("{\"reject\": true}") for _ in iter(sys.stdin.readline, "")]'
expect_run 2 "does not support join" --site $t $t.lines -- python3 tests/difftest/site_extract.py
expect_run 2 "usage" --site $t $t.extract 0 -- python3 tests/difftest/site_extract.py
expect_run 2 "cannot be combined" --consumer --superset Nonject.Examples.AdHoc \
  Nonject.Examples.AdHoc.vlsReader -- python3 tests/difftest/vls_reader.py

[ "$fail" -eq 0 ] && echo "difftest: all tests passed"
exit "$fail"
