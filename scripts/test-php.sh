#!/usr/bin/env bash
# Compares the PHP blocks and guards with the installed PHP: writes the cases with
# `lake exe block-cases --php` and runs them with scripts/BlockPhp.php.
# usage: scripts/test-php.sh [--no-databases]
set -euo pipefail
cd "$(dirname "$0")/.."
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe block-cases --php --count "${BLOCK_CASES_COUNT:-500}" --seed "${BLOCK_CASES_SEED:-1}" > "$cases"
php scripts/BlockPhp.php "$@" < "$cases"
