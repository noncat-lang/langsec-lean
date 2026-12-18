#!/usr/bin/env bash
# Compares the shell model with dash and bash: writes the cases with
# `lake exe shell-cases` and runs them with scripts/test-shells.py.
set -euo pipefail
cd "$(dirname "$0")/.."
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe shell-cases --count "${SHELL_CASES_COUNT:-2000}" --seed "${SHELL_CASES_SEED:-1}" > "$cases"
python3 scripts/test-shells.py "$@" < "$cases"
