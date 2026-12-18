import json
import shlex
import sys

for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": shlex.quote(value)}), flush=True)
