import html
import json
import sys

for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": html.escape(value)}), flush=True)
