"""Escapes a quoted string and drops control characters, as Spring's ContentDisposition does.
With the argument "keep-tab", a tab stays."""
import json
import re
import sys


def encode(s: str) -> str:
    controls = r"[\x00-\x08\x0a-\x1f\x7f]" if "keep-tab" in sys.argv else r"[\x00-\x1f\x7f]"
    return re.sub(r'(["\\])', r"\\\1", re.sub(controls, "", s))


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
