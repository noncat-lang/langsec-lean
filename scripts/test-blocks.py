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
  py.split[S]       text.split(S), a separator of several characters
  java.split[S]     text.split(S) in Java
  json              json.loads(text) (the tokens of the value, keys in order) and
                    JSON.parse(text) in Node (scripts/BlockJson.js: accepted, same value)
  py.csvfield       csv.writer(...).writerow([v, v]) (QUOTE_MINIMAL)
  py.csvonlyfield   csv.writer(...).writerow([v])
  py.shlex          shlex.quote(v)
  coreutils.ls-b    `ls -b` on a directory with a file named v
  py.json.dumps     json.dumps(v, ensure_ascii=False)
  py.json.dumps.ascii  json.dumps(v) (the default ensure_ascii=True)
  js.stringify      JSON.stringify(v) in Node

  py.notin[S]       S not in v (a validator)
  py.notin+[S]      v and S not in v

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


def json_tokens(v):
    """The block's tokens for a value json.loads returned (objects as ("obj", pairs))."""
    if isinstance(v, tuple):
        out = [["op", "{"]]
        for i, (k, x) in enumerate(v[1]):
            if i:
                out.append(["op", ","])
            out += [["str", k], ["op", ":"]] + json_tokens(x)
        return out + [["op", "}"]]
    if isinstance(v, list):
        out = [["op", "["]]
        for i, x in enumerate(v):
            if i:
                out.append(["op", ","])
            out += json_tokens(x)
        return out + [["op", "]"]]
    if isinstance(v, str):
        return [["str", v]]
    if v is True or v is False or v is None:
        return [["lit", json.dumps(v)]]
    return [["num", v]]


def py_json(text):
    return json.loads(text, object_pairs_hook=lambda ps: ("obj", ps))


def with_numbers(expect):
    """The block's tokens, with each number literal read by Python's parser."""
    return [[k, json.loads(t)] if k == "num" else [k, t] for k, t in expect]


def plain(v):
    """A parsed value with dicts as dicts and numbers as floats (inf as JSON's null)."""
    if isinstance(v, tuple):
        return {k: plain(x) for k, x in v[1]}
    if isinstance(v, dict):
        return {k: plain(x) for k, x in v.items()}
    if isinstance(v, list):
        return [plain(x) for x in v]
    if isinstance(v, bool) or v is None or isinstance(v, str):
        return v
    f = float(v)
    return None if f in (float("inf"), float("-inf")) else f


def node(requests):
    r = subprocess.run(["node", os.path.join(HERE, "BlockJson.js")],
                       input="".join(json.dumps(q) + "\n" for q in requests).encode(),
                       capture_output=True, check=True)
    return [json.loads(l) for l in r.stdout.decode().split("\n") if l]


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

    def split_all(self, texts, sep=","):
        data = "".join(t.encode("utf-8").hex() + "\n" for t in texts)
        r = subprocess.run(["java", "-cp", self.dir, "BlockSplit", sep], input=data.encode(),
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
    node_cases = []

    def fail(c, got):
        nonlocal failures
        failures += 1
        if failures <= 20:
            print(f"MISMATCH {json.dumps(c, ensure_ascii=False)}\n  real: {got!r}")

    for c in cases:
        key = c.get("block") or c.get("encoder") or c.get("validator")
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
            elif b.startswith("py.split[") and b.endswith("]"):
                sep = b[len("py.split["):-1]
                if t.split(sep) != fields(e):
                    fail(c, t.split(sep))
            elif b.startswith("java.split[") and b.endswith("]"):
                java_cases.append(c)
            elif b == "json":
                try:
                    real = json_tokens(py_json(t))
                except (ValueError, RecursionError) as x:
                    real = f"error: {x}"
                if real != with_numbers(e):
                    fail(c, real)
                node_cases.append(c)
            else:
                fail(c, "unknown block")
        elif "validator" in c:
            k, v, e = c["validator"], c["value"], c["expect"]
            if k.startswith("py.notin[") and k.endswith("]"):
                real = k[len("py.notin["):-1] not in v
            elif k.startswith("py.notin+[") and k.endswith("]"):
                real = bool(v) and k[len("py.notin+["):-1] not in v
            else:
                fail(c, "unknown validator")
                continue
            if real != e:
                fail(c, real)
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
            elif k == "py.json.dumps":
                if json.dumps(v, ensure_ascii=False) != e:
                    fail(c, json.dumps(v, ensure_ascii=False))
            elif k == "py.json.dumps.ascii":
                if json.dumps(v) != e:
                    fail(c, json.dumps(v))
            elif k == "js.stringify":
                node_cases.append(c)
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
        by_sep = {}
        for c in java_cases:
            b = c["block"]
            sep = "," if b == "java.split," else b[len("java.split["):-1]
            by_sep.setdefault(sep, []).append(c)
        for sep, cs in by_sep.items():
            results = java.split_all([c["text"] for c in cs], sep)
            for c, real in zip(cs, results):
                if real != fields(c["expect"]):
                    fail(c, real)

    if node_cases:
        answers = node([c["text"] if "block" in c else {"stringify": c["value"]}
                        for c in node_cases])
        for c, a in zip(node_cases, answers):
            if "block" in c:
                if not a["ok"]:
                    fail(c, "JSON.parse rejects it")
                elif plain(json.loads(a["v"])) != plain(py_json(c["text"])):
                    fail(c, a["v"])
            elif a["s"] != c["expect"]:
                fail(c, a["s"])

    for k in sorted(counted):
        print(f"{k}: {counted[k]} cases, {rejected.get(k, 0)} rejected by the model")
    if failures:
        print(f"{failures} mismatches")
        return 1
    print("all cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
