import json
import sys


def encode(s: str) -> str:
    # Replaces & last, so the entities written before are escaped again.
    for c, r in [("<", "&lt;"), (">", "&gt;"), ('"', "&quot;"), ("'", "&#x27;"), ("&", "&amp;")]:
        s = s.replace(c, r)
    return s


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
