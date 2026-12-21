"""Consumer adapter (buggy, leaves \\xHH undecoded): a strict reader of vls documents (headers `name:`, one name per
line, an empty line between groups; escapes \\\\ \\n \\t \\: \\xHH)."""
import json
import sys

HEX = "0123456789abcdef"


def read(text):
    toks = []
    i = 0
    while i < len(text):
        if text[i] == "\n":
            toks.append(["group", ""])
            i += 1
            continue
        name = ""
        while True:
            if i >= len(text):
                return None  # no newline at the end
            c = text[i]
            if c == "\n":
                toks.append(["name", name])
                i += 1
                break
            if c == ":":
                if i + 1 < len(text) and text[i + 1] == "\n":
                    toks.append(["header", name])
                    i += 2
                    break
                return None
            if c == "\\":
                e = text[i + 1] if i + 1 < len(text) else ""
                if e in "\\nt:" and e:
                    name += {"\\": "\\", "n": "\n", "t": "\t", ":": ":"}[e]
                    i += 2
                elif e == "x" and i + 3 < len(text) and text[i + 2] in HEX and text[i + 3] in HEX:
                    name += text[i:i + 4]  # bug: \xHH not decoded
                    i += 4
                else:
                    return None
                continue
            name += c
            i += 1
    return toks


for line in sys.stdin:
    t = read(json.loads(line)["text"])
    print(json.dumps({"reject": True} if t is None else {"tokens": t}), flush=True)
