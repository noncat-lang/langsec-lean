#!/usr/bin/env bash
# Compares the HTML model with html5lib's tokenizer: writes the cases with
# `lake exe html-cases` and runs them with scripts/test-html.py.
set -euo pipefail
cd "$(dirname "$0")/.."
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe html-cases --count "${HTML_CASES_COUNT:-3000}" --seed "${HTML_CASES_SEED:-1}" > "$cases"
python3 scripts/test-html.py < "$cases"
