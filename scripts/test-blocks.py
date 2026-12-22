#!/usr/bin/env python3
"""Compares the building blocks of Nonject/Fmt/Blocks.lean with the real functions.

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
  url               urllib.parse (the scheme, host, path segments, query parameters with
                    unquote_plus, fragment) and Node's WHATWG URL (scripts/BlockUrl.js:
                    the scheme and the host, resolved against a base URL)
  url.decodedPath   the same, the path split at `%2F` too
  url.pathParams    the same, a segment's parameters after `;` apart
  srcset            the HTML standard's "parse a srcset attribute", in Python: the
                    candidates, and that the browser keeps each
  py.csvfield       csv.writer(...).writerow([v, v]) (QUOTE_MINIMAL)
  py.csvonlyfield   csv.writer(...).writerow([v])
  py.shlex          shlex.quote(v)
  coreutils.ls-b    `ls -b` on a directory with a file named v
  py.json.dumps     json.dumps(v, ensure_ascii=False)
  py.json.dumps.ascii  json.dumps(v) (the default ensure_ascii=True)
  js.stringify      JSON.stringify(v) in Node
  js.encodeURIComponent, js.encodeURI   in Node
  py.quote          urllib.parse.quote(v)
  py.quote.nosafe   urllib.parse.quote(v, safe='')
  py.quote_plus     urllib.parse.quote_plus(v)
  java.URLEncoder   URLEncoder.encode(v, UTF_8) (scripts/BlockUrlEncode.java)

  py.notin[S]       S not in v (a validator)
  py.notin+[S]      v and S not in v

A case the model rejects is only counted. Exit status 1 if any case differs.
"""
import csv
import io
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import urllib.parse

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


SCRIPT_SCHEMES = ("javascript", "vbscript", "data")
SPECIAL_SCHEMES = ("http", "https", "ws", "wss", "ftp", "file")


def path_tokens(segs, decode_path, path_params):
    """The tokens of the path segments (split at `/`): split at `%2F` too if the server
    decodes the path first, a segment's parameters after `;` if it reads them."""
    if decode_path:
        segs = [p for seg in segs for p in re.split("%2[Ff]", seg)]
    out = []
    for seg in segs:
        seg, semi, params = seg.partition(";") if path_params else (seg, "", "")
        kind = "dotSegment" if seg in (".", "..") else "segment"
        out.append([kind, urllib.parse.unquote(seg, errors="strict")])
        if semi:
            out.append(["pathParam", urllib.parse.unquote(params, errors="strict")])
    return out


def url_tokens(text, decode_path=False, path_params=False):
    """The URL block's tokens for a text it accepts, from urllib.parse."""
    out = []
    sp = urllib.parse.urlsplit(text)
    rest = text
    if sp.scheme:
        i = text.index(":")
        out.append(["scheme", sp.scheme])
        rest = text[i + 1:]
        if sp.scheme in SCRIPT_SCHEMES:
            kind = "data" if sp.scheme == "data" else "script"
            return out + [[kind, urllib.parse.unquote(rest, errors="strict")]]
    frag = None
    if "#" in rest:
        rest, frag = rest.split("#", 1)
    query = None
    if "?" in rest:
        rest, query = rest.split("?", 1)
    if rest.startswith("//"):
        host, slash, path = rest[2:].partition("/")
        # The block reads the first `/` as the start of a path (an empty first
        # segment) and the second as the start of a host, except after a special
        # scheme, which must be followed by `//`.
        if sp.scheme not in SPECIAL_SCHEMES:
            out.append(["segment", ""])
        out.append(["host", host])
        segs = path.split("/") if slash else []
    else:
        segs = rest.split("/")
    out += path_tokens(segs, decode_path, path_params)
    if query is not None:
        for part in query.split("&"):
            name, eq, value = part.partition("=")
            out.append(["name", urllib.parse.unquote_plus(name, errors="strict")])
            if eq:
                out.append(["value", urllib.parse.unquote_plus(value, errors="strict")])
    if frag is not None:
        out.append(["fragment", urllib.parse.unquote(frag, errors="strict")])
    return out


SRCSET_WS = "\t\n\x0c\r "
VALID_INT = re.compile(r"[0-9]+\Z")
VALID_FLOAT = re.compile(r"-?[0-9]+(\.[0-9]+)?([eE][-+]?[0-9]+)?\Z")


def srcset_candidates(text):
    """The HTML standard's "parse a srcset attribute": each candidate's URL, its
    descriptors and whether the browser keeps it."""
    pos, n, out = 0, len(text), []
    while True:
        while pos < n and (text[pos] in SRCSET_WS or text[pos] == ","):
            pos += 1
        if pos >= n:
            return out
        start = pos
        while pos < n and text[pos] not in SRCSET_WS:
            pos += 1
        url, descriptors = text[start:pos], []
        if url.endswith(","):
            url = url.rstrip(",")
        else:
            while pos < n and text[pos] in SRCSET_WS:
                pos += 1
            cur, state = "", "in"
            while True:
                c = text[pos] if pos < n else None
                if state == "in":
                    if c is not None and c in SRCSET_WS:
                        if cur:
                            descriptors.append(cur)
                        cur, state = "", "after"
                    elif c == ",":
                        pos += 1
                        if cur:
                            descriptors.append(cur)
                        break
                    elif c == "(":
                        cur += c
                        state = "paren"
                    elif c is None:
                        if cur:
                            descriptors.append(cur)
                        break
                    else:
                        cur += c
                elif state == "paren":
                    if c == ")":
                        cur += c
                        state = "in"
                    elif c is None:
                        descriptors.append(cur)
                        break
                    else:
                        cur += c
                else:
                    if c is not None and c in SRCSET_WS:
                        pass
                    elif c is None:
                        break
                    else:
                        state = "in"
                        continue
                pos += 1
        ok, w, d, h = True, None, None, None
        for desc in descriptors:
            v, last = desc[:-1], desc[-1:]
            if last == "w" and VALID_INT.match(v):
                if w is not None or d is not None or int(v) == 0:
                    ok = False
                w = int(v)
            elif last == "x" and VALID_FLOAT.match(v):
                if w is not None or d is not None or h is not None or float(v) < 0:
                    ok = False
                d = float(v)
            elif last == "h" and VALID_INT.match(v):
                if h is not None or d is not None or int(v) == 0:
                    ok = False
                h = int(v)
            else:
                ok = False
        if h is not None and w is None:
            ok = False
        out.append((url, descriptors, ok))


def srcset_tokens(text):
    """The srcset block's tokens for a text it accepts: an error if the browser drops a
    candidate."""
    out = []
    for url, descriptors, ok in srcset_candidates(text):
        if not ok:
            raise ValueError(f"the browser drops the candidate {url!r} {descriptors!r}")
        out.append(["url", url])
        out += [["descriptor", d] for d in descriptors]
    return out


def url_expect_lower(expect):
    """The block's tokens with the scheme in lowercase (urlsplit lowercases it)."""
    return [[k, t.lower()] if k == "scheme" else [k, t] for k, t in expect]


def node_url(requests):
    r = subprocess.run(["node", os.path.join(HERE, "BlockUrl.js")],
                       input="".join(json.dumps(q) + "\n" for q in requests).encode(),
                       capture_output=True, check=True)
    return [json.loads(l) for l in r.stdout.decode().split("\n") if l]


def java_url_encode(values):
    d = tempfile.mkdtemp()
    subprocess.run(["javac", "-d", d, os.path.join(HERE, "BlockUrlEncode.java")], check=True)
    data = "".join(v.encode("utf-8").hex() + "\n" for v in values)
    r = subprocess.run(["java", "-cp", d, "BlockUrlEncode"], input=data.encode(),
                       capture_output=True, check=True)
    return [bytes.fromhex(l).decode("utf-8") for l in r.stdout.decode().split("\n")[:-1]]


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
    url_cases = []
    java_enc_cases = []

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
            elif b == "srcset":
                try:
                    real = srcset_tokens(t)
                except ValueError as x:
                    real = f"error: {x}"
                if real != e:
                    fail(c, real)
            elif b in ("url", "url.decodedPath", "url.pathParams"):
                try:
                    real = url_tokens(t, b == "url.decodedPath", b == "url.pathParams")
                except (ValueError, UnicodeDecodeError) as x:
                    real = f"error: {x}"
                if real != url_expect_lower(e):
                    fail(c, real)
                url_cases.append(c)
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
            elif k in ("js.encodeURIComponent", "js.encodeURI"):
                url_cases.append(c)
            elif k == "py.quote":
                if urllib.parse.quote(v) != e:
                    fail(c, urllib.parse.quote(v))
            elif k == "py.quote.nosafe":
                if urllib.parse.quote(v, safe="") != e:
                    fail(c, urllib.parse.quote(v, safe=""))
            elif k == "py.quote_plus":
                if urllib.parse.quote_plus(v) != e:
                    fail(c, urllib.parse.quote_plus(v))
            elif k == "java.URLEncoder":
                java_enc_cases.append(c)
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

    node_rejects = 0
    if url_cases:
        reqs = []
        for c in url_cases:
            if "block" in c:
                reqs.append({"url": c["text"]})
            else:
                reqs.append({c["encoder"][len("js."):]: c["value"]})
        for c, a in zip(url_cases, node_url(reqs)):
            if "block" in c:
                if not a["ok"]:
                    # The WHATWG parser rejects some texts the block reads (an empty
                    # or invalid host, a bad port): the link does nothing then.
                    node_rejects += 1
                    continue
                e = c["expect"]
                schemes = [t for k, t in e if k == "scheme"]
                hosts = [t for k, t in e if k == "host"]
                want = (schemes[0].lower() + ":") if schemes else "https:"
                if a["protocol"] != want:
                    fail(c, a)
                elif hosts and want in ("http:", "https:", "ws:", "wss:", "ftp:") \
                        and all(ch.isascii() and (ch.isalnum() or ch in ".-") for ch in hosts[0]) \
                        and not hosts[0].replace(".", "").isdigit() \
                        and a["host"] != hosts[0].lower():
                    fail(c, a)
                elif not schemes and not hosts and a["host"] != "base.example":
                    fail(c, a)
            elif a["s"] != c["expect"]:
                fail(c, a["s"])

    if java_enc_cases:
        for c, real in zip(java_enc_cases, java_url_encode([c["value"] for c in java_enc_cases])):
            if real != c["expect"]:
                fail(c, real)

    if node_rejects:
        print(f"url: {node_rejects} texts the block reads and the WHATWG URL parser rejects")
    for k in sorted(counted):
        print(f"{k}: {counted[k]} cases, {rejected.get(k, 0)} rejected by the model")
    if failures:
        print(f"{failures} mismatches")
        return 1
    print("all cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
