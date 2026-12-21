#!/usr/bin/env bash
# Compares the building blocks with the real functions (Python, Java, wc, ls):
# writes the cases with `lake exe block-cases` and runs them with
# scripts/test-blocks.py.
set -euo pipefail
cd "$(dirname "$0")/.."
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe block-cases --count "${BLOCK_CASES_COUNT:-500}" --seed "${BLOCK_CASES_SEED:-1}" > "$cases"
python3 scripts/test-blocks.py < "$cases"
