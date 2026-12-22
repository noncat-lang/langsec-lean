#!/usr/bin/env bash
# Compares the JavaScript block with acorn (pinned in scripts/javascript/package-lock.json):
# writes the cases with `lake exe block-cases --javascript` and runs them with
# scripts/javascript/compare.js.
set -euo pipefail
cd "$(dirname "$0")/.."
npm ci --prefix scripts/javascript --ignore-scripts --no-audit --no-fund --silent
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe block-cases --javascript --count "${BLOCK_CASES_COUNT:-5000}" --seed "${BLOCK_CASES_SEED:-1}" > "$cases"
node scripts/javascript/compare.js < "$cases"
