import json
import sys


def encode(s: str) -> str:
    # Wraps in single quotes but forgets the quotes inside the value.
    return "'" + s + "'"


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
