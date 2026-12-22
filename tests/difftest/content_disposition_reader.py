"""Consumer adapter: a strict reader of Content-Disposition values, from the grammar of
RFC 9110 (sections 5.6.2 to 5.6.6), as a regular expression."""
import json
import re
import sys

TOKEN = r"[!#$%&'*+\-.^_`|~0-9A-Za-z]+"
QUOTED = r'"(?:[^"\\\x00-\x1f\x7f]|\\[^\x00-\x1f\x7f])*"'
PARAMETER = rf"; *({TOKEN})=({TOKEN}|{QUOTED})"


def read(text):
    if not re.fullmatch(rf"{TOKEN}(?:{PARAMETER})*", text):
        return None
    kind = re.match(TOKEN, text)
    toks = [["type", kind.group()]]
    for name, value in re.findall(PARAMETER, text[kind.end():]):
        if value.startswith('"'):
            value = re.sub(r"\\(.)", r"\1", value[1:-1], flags=re.S)
        toks += [["name", name], ["value", value]]
    return toks


for line in sys.stdin:
    t = read(json.loads(line)["text"])
    print(json.dumps({"reject": True} if t is None else {"tokens": t}), flush=True)
