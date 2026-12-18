import json
import sys


def accept(s: str) -> bool:
    # Looks right, but str.isdigit() also accepts non-ASCII digits such as '١' and '²'.
    return s.isdigit()


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"accept": accept(value)}), flush=True)
