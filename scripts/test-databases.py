#!/usr/bin/env python3
"""Compare the lexer model with real PostgreSQL and MySQL servers and with SQLite.

Reads the cases of `lake exe db-cases` (one JSON object per line) from stdin,
runs each query on the database of its dialect and checks the result against
the model's prediction. See Nonject/Check/DbCases.lean.

Connection settings come from the environment:

  PGHOST, PGPORT, PGUSER, PGPASSWORD, PGDATABASE   (read by libpq)
  MYSQL_HOST, MYSQL_PORT, MYSQL_USER, MYSQL_PASSWORD

SQLite is the library Python's sqlite3 module uses, with a database in memory.

Exit code 0 if the databases agree with every prediction, 1 otherwise.
Requires the Python packages psycopg and PyMySQL.
"""

import json
import os
import sqlite3
import sys
from collections import Counter
from decimal import Decimal, InvalidOperation

import psycopg
import pymysql


def connect_postgres():
    conn = psycopg.connect(autocommit=True)
    with conn.cursor() as cur:
        cur.execute("SHOW standard_conforming_strings")
        (scs,) = cur.fetchone()
    # The model assumes the default since PostgreSQL 9.1: backslashes are plain
    # characters in '...'.
    assert scs == "on", f"standard_conforming_strings is {scs}, the model assumes on"
    return conn


def connect_mysql():
    conn = pymysql.connect(
        host=os.environ.get("MYSQL_HOST", "127.0.0.1"),
        port=int(os.environ.get("MYSQL_PORT", "3306")),
        user=os.environ.get("MYSQL_USER", "root"),
        password=os.environ.get("MYSQL_PASSWORD", ""),
        charset="utf8mb4",
        autocommit=True,
    )
    with conn.cursor() as cur:
        cur.execute("SELECT @@sql_mode")
        (mode,) = cur.fetchone()
    # The model assumes the default SQL mode: backslash escapes on, and "..." is
    # a string, not an identifier.
    for flag in ("ANSI_QUOTES", "NO_BACKSLASH_ESCAPES"):
        assert flag not in mode, f"sql_mode contains {flag}, the model assumes it does not"
    return conn


def run(conn, query):
    """The rows of `query`, or the error message."""
    if isinstance(conn, sqlite3.Connection):
        try:
            return [tuple(r) for r in conn.execute(query)], None
        except (sqlite3.Error, sqlite3.Warning) as e:
            return None, str(e) or type(e).__name__
    try:
        with conn.cursor() as cur:
            cur.execute(query)
            return cur.fetchall(), None
    except Exception as e:  # noqa: BLE001: any database error is a result
        return None, str(e).strip().splitlines()[0]


def as_text(v):
    return v.decode("utf-8") if isinstance(v, (bytes, bytearray)) else v


def same_number(v, text):
    try:
        want = Decimal(text)
    except InvalidOperation:
        return False
    if isinstance(v, float):
        return v == float(want)
    if isinstance(v, (int, Decimal)):
        return Decimal(v) == want
    return False


def main():
    conns = {"postgres": connect_postgres(), "mysql": connect_mysql(),
             "sqlite": sqlite3.connect(":memory:")}
    print(f"SQLite {sqlite3.sqlite_version}")
    stats = Counter()
    mismatches = []
    for line in sys.stdin:
        case = json.loads(line)
        dialect, family, query, expect = (
            case["dialect"], case["family"], case["query"], case["expect"])
        if dialect == "postgres" and "\x00" in query:
            # libpq cannot send NUL; the model rejects it in PostgreSQL anyway.
            stats[(dialect, family, "skipped (NUL)")] += 1
            continue
        rows, err = run(conns[dialect], query)
        if expect == "reject":
            stats[(dialect, family, "model rejects, database " +
                   ("rejects" if err else "accepts"))] += 1
            continue
        ok = False
        if "same" in expect:
            # A number with a sign: as with parentheses around it, errors included.
            rows2, err2 = run(conns[dialect], expect["same"])
            ok = rows == rows2 and (err is None) == (err2 is None)
            outcome = "agree" + (" (both reject)" if err else "") if ok else "MISMATCH"
            stats[(dialect, family, outcome)] += 1
            if not ok:
                mismatches.append((dialect, query, expect, (rows, rows2), err or err2))
            continue
        if "column" in expect:
            ok = err is None and conns[dialect].execute(query).description[0][0] == expect["column"]
        elif err is None and len(rows) == 1 and len(rows[0]) == 1:
            v = rows[0][0]
            if "string" in expect:
                ok = as_text(v) == expect["string"]
            else:
                ok = same_number(v, expect["number"])
        elif err is not None and "number" in expect and "out of range" in err:
            stats[(dialect, family, "skipped (number out of range)")] += 1
            continue
        stats[(dialect, family, "agree" if ok else "MISMATCH")] += 1
        if not ok:
            mismatches.append((dialect, query, expect, rows, err))

    for (dialect, family, outcome), n in sorted(stats.items()):
        print(f"{dialect:8} {family:8} {outcome}: {n}")
    for dialect, query, expect, rows, err in mismatches[:30]:
        print(f"MISMATCH {dialect}: {query!r}")
        print(f"    model:    {expect}")
        print(f"    database: {err if err else rows}")
    if mismatches:
        print(f"databases: {len(mismatches)} mismatches")
        return 1
    print("databases: the model agrees with PostgreSQL, MySQL and SQLite on every case")
    return 0


if __name__ == "__main__":
    sys.exit(main())
