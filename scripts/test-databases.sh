#!/usr/bin/env bash
# Compares the lexer model with real PostgreSQL and MySQL servers: writes the
# cases with `lake exe db-cases` and runs them with scripts/test-databases.py.
# Connection settings: PGHOST, PGPORT, PGUSER, PGPASSWORD, PGDATABASE and
# MYSQL_HOST, MYSQL_PORT, MYSQL_USER, MYSQL_PASSWORD.
set -euo pipefail
cd "$(dirname "$0")/.."
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
lake exe db-cases --count "${DB_CASES_COUNT:-2000}" --seed "${DB_CASES_SEED:-1}" > "$cases"
python3 scripts/test-databases.py < "$cases"
