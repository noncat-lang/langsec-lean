"""Encoder adapter: one field as Python's csv.writer writes it (default dialect)."""
import csv
import io
import json
import sys

for line in sys.stdin:
    v = json.loads(line)["input"]
    buf = io.StringIO()
    csv.writer(buf).writerow([v, ""])
    print(json.dumps({"output": buf.getvalue()[: -len(",\r\n")]}), flush=True)
