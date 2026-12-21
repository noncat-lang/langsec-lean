"""Encoder adapter (buggy): quotes a field when needed, but does not double `"`."""
import json
import sys

for line in sys.stdin:
    v = json.loads(line)["input"]
    if any(c in v for c in ',"\r\n'):
        v = '"' + v + '"'
    print(json.dumps({"output": v}), flush=True)
