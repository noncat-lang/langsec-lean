#!/usr/bin/env python3
"""Compare the HTML model with html5lib's tokenizer.

Reads the cases of `lake exe html-cases` from stdin, tokenizes each text with
html5lib (an implementation of the WHATWG tokenizer) and checks that it gets
exactly the tokens the model predicts. See Nonject/Check/HtmlCases.lean.

html5lib's tree builder switches the tokenizer into the raw text states after
`<script>`, `<style>` and the like; this script does the same, since it runs the
tokenizer alone. Parse errors are ignored: the model's claim is about tokens.

Exit code 0 if html5lib agrees with every prediction, 1 otherwise.
Requires the Python package html5lib.
"""

import json
import sys
from collections import Counter

from html5lib._tokenizer import HTMLTokenizer
from html5lib.constants import tokenTypes

RAWTEXT = {"style", "xmp", "iframe", "noembed", "noframes"}
RCDATA = {"textarea", "title"}

T = {v: k for k, v in tokenTypes.items()}


def tokenize(text):
    tok = HTMLTokenizer(text)
    out = []
    for t in tok:
        kind = T[t["type"]]
        if kind == "ParseError":
            continue
        if kind in ("Characters", "SpaceCharacters"):
            if out and out[-1][0] == "text":
                out[-1][1] += t["data"]
            else:
                out.append(["text", t["data"]])
        elif kind == "StartTag":
            attrs = sorted([k, v] for k, v in t["data"].items())
            out.append(["start", t["name"], attrs, bool(t.get("selfClosing"))])
            name = t["name"]
            if name == "script":
                tok.state = tok.scriptDataState
            elif name in RAWTEXT:
                tok.state = tok.rawtextState
            elif name in RCDATA:
                tok.state = tok.rcdataState
        elif kind == "EndTag":
            out.append(["end", t["name"]])
        elif kind == "Comment":
            out.append(["comment"])
        elif kind == "Doctype":
            out.append(["doctype"])
    # The content of a script is a token of its own, that of the other raw text elements
    # is not part of the model's tokens.
    result, raw = [], None
    for t in out:
        if raw == "script":
            result.append(["script", t[1] if t[0] == "text" else ""])
        if t[0] != "text" or not raw:
            result.append(t)
        raw = t[1] if t[0] == "start" and t[1] in RAWTEXT | RCDATA | {"script"} else None
    return [t for t in result if t != ["text", ""]]


def normalize(expect):
    """First attribute wins, as in the tokenizer; attributes sorted for comparison."""
    out = []
    for t in expect:
        if t[0] == "start":
            seen, attrs = set(), []
            for k, v in t[2]:
                if k not in seen:
                    seen.add(k)
                    attrs.append([k, v])
            out.append(["start", t[1], sorted(attrs), t[3]])
        else:
            out.append(t)
    return out


def main():
    stats = Counter()
    mismatches = []
    for line in sys.stdin:
        case = json.loads(line)
        text, expect = case["text"], case["expect"]
        if expect == "reject":
            stats["model rejects"] += 1
            continue
        got = tokenize(text)
        if got == normalize(expect):
            stats["agree"] += 1
        else:
            stats["MISMATCH"] += 1
            mismatches.append((text, normalize(expect), got))
    for outcome, n in sorted(stats.items()):
        print(f"html5lib {outcome}: {n}")
    for text, expect, got in mismatches[:20]:
        print(f"MISMATCH {text!r}")
        print(f"    model:    {expect}")
        print(f"    html5lib: {got}")
    if mismatches:
        print(f"html: {len(mismatches)} mismatches")
        return 1
    print("html: the model agrees with html5lib on every case")
    return 0


if __name__ == "__main__":
    sys.exit(main())
