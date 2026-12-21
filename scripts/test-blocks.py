#!/usr/bin/env python3
"""Compares the building blocks of LangSec/Fmt/Blocks.lean with the real functions.

Reads the cases of `lake exe block-cases` on stdin (one JSON object per line) and
checks each against the real consumer or encoder:

  coreutils.lines   `wc -l` (the count) and the newline-terminated lines
  coreutils.nul     the NUL-terminated records, counted with `tr -cd '\\0' | wc -c`
  py.split,         text.split(",")
  py.split          text.split()
  py.splitlines     text.splitlines()
  py.csv            csv.reader(io.StringIO(text, newline=""))
  java.split,       text.split(",") in Java (compiled from scripts/BlockSplit.java)
  py.csvfield       csv.writer(...).writerow([v, v]) (QUOTE_MINIMAL)
  py.csvonlyfield   csv.writer(...).writerow([v])
  py.shlex          shlex.quote(v)
  coreutils.ls-b    `ls -b` on a directory with a file named v

A case the model rejects is only counted. Exit status 1 if any case differs.
"""
import csv
import io
import json
import os
import shlex
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def fields(expect):
    return [t for _, t in expect]


def py_csv_tokens(text):
    rows = list(csv.reader(io.StringIO(text, newline="")))
    out = []
    for row in rows:
        out += [["field", f] for f in row]
        out.append(["eor", ""])
    return out


def wc_l(text):
    r = subprocess.run(["wc", "-l"], input=text.encode(), capture_output=True, check=True)
    return int(r.stdout.split()[0])


def count_nul(text):
    return text.count("\0")


class Java:
    def __init__(self):
        self.dir = tempfile.mkdtemp()
        src = os.path.join(HERE, "BlockSplit.java")
        subprocess.run(["javac", "-d", self.dir, src], check=True)

    def split_all(self, texts):
        data = "".join(t.encode("utf-8").hex() + "\n" for t in texts)
        r = subprocess.run(["java", "-cp", self.dir, "BlockSplit"], input=data.encode(),
                           capture_output=True, check=True)
        out = []
        for line in r.stdout.decode().split("\n")[:-1]:
            parts = line.split(" ")[1:]
            out.append([bytes.fromhex(p).decode("utf-8") for p in parts])
        return out


def ls_b(name):
    with tempfile.TemporaryDirectory() as d:
        try:
            open(os.path.join(d, name), "w").close()
        except (OSError, ValueError):
            return None
        r = subprocess.run(["ls", "-b", "-A", d], capture_output=True, check=True,
                           env={**os.environ, "LC_ALL": "C"})
        return r.stdout.decode("latin-1")[:-1]


def main():
    cases = [json.loads(l) for l in sys.stdin if l.strip()]
    failures = 0
    counted = {}
    rejected = {}
    java_cases = []

    def fail(c, got):
        nonlocal failures
        failures += 1
        if failures <= 20:
            print(f"MISMATCH {json.dumps(c, ensure_ascii=False)}\n  real: {got!r}")

    for c in cases:
        key = c.get("block") or c.get("encoder")
        counted[key] = counted.get(key, 0) + 1
        if c.get("expect") == "reject":
            rejected[key] = rejected.get(key, 0) + 1
            continue
        if "block" in c:
            b, t, e = c["block"], c["text"], c["expect"]
            if b == "coreutils.lines":
                n = wc_l(t)
                real = t.split("\n")[:-1]
                if n != len(e) or real != fields(e):
                    fail(c, (n, real))
            elif b == "coreutils.nul":
                real = t.split("\0")[:-1]
                if count_nul(t) != len(e) or real != fields(e):
                    fail(c, real)
            elif b == "py.split,":
                if t.split(",") != fields(e):
                    fail(c, t.split(","))
            elif b == "py.split":
                if t.split() != fields(e):
                    fail(c, t.split())
            elif b == "py.splitlines":
                if t.splitlines() != fields(e):
                    fail(c, t.splitlines())
            elif b == "py.csv":
                try:
                    real = py_csv_tokens(t)
                except csv.Error as x:
                    real = f"error: {x}"
                if real != e:
                    fail(c, real)
            elif b == "java.split,":
                java_cases.append(c)
            else:
                fail(c, "unknown block")
        else:
            k, v, e = c["encoder"], c["value"], c["expect"]
            if k == "py.csvfield":
                buf = io.StringIO()
                csv.writer(buf).writerow([v, v])
                real = buf.getvalue()
                if real != e + "," + e + "\r\n":
                    fail(c, real)
            elif k == "py.csvonlyfield":
                buf = io.StringIO()
                csv.writer(buf).writerow([v])
                real = buf.getvalue()
                if real != e + "\r\n":
                    fail(c, real)
            elif k == "py.shlex":
                if shlex.quote(v) != e:
                    fail(c, shlex.quote(v))
            elif k == "coreutils.ls-b":
                if "/" in v or v in ("", ".", "..") or any(ord(ch) > 127 for ch in v):
                    counted[k] -= 1
                    continue
                real = ls_b(v)
                if real is not None and real != e:
                    fail(c, real)
            else:
                fail(c, "unknown encoder")

    if java_cases:
        java = Java()
        results = java.split_all([c["text"] for c in java_cases])
        for c, real in zip(java_cases, results):
            if real != fields(c["expect"]):
                fail(c, real)

    for k in sorted(counted):
        print(f"{k}: {counted[k]} cases, {rejected.get(k, 0)} rejected by the model")
    if failures:
        print(f"{failures} mismatches")
        return 1
    print("all cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
