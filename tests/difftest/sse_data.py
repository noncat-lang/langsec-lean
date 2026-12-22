"""Spring's SseUtils.appendFieldValue("data", s, out): one break for \\r\\n, \\r or \\n."""
import json
import re
import sys


def encode(s: str) -> str:
    return re.sub(r"\r\n|\r|\n", "\ndata: ", s)


for line in sys.stdin:
    value = json.loads(line)["input"]
    print(json.dumps({"output": encode(value)}), flush=True)
