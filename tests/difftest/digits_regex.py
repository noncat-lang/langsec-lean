import json
import re
import sys


def accept(s: str) -> bool:
    return re.fullmatch(r"[0-9]+", s) is not None


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"accept": accept(value)}), flush=True)
