import json
import sys


def encode(s: str) -> str:
    return s.replace("'", "''")


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
