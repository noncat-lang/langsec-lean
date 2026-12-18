import json
import sys


def encode(s: str) -> str:
    # Bug: only the first quote is doubled.
    return s.replace("'", "''", 1)


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
