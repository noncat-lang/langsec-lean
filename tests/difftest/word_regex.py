# In Python, \w matches the letters and digits of every script.
import json
import re
import sys


def accept(s: str) -> bool:
    return re.fullmatch(r"[\w\-_()]+", s) is not None


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"accept": accept(value)}), flush=True)
