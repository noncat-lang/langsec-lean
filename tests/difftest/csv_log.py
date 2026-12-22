"""Whole-site adapter: a CSV record as a log line; fields with line breaks are rejected."""
import csv
import io
import json
import sys

for line in sys.stdin:
    user, comment = json.loads(line)["inputs"]
    if any(c in user + comment for c in "\r\n"):
        print(json.dumps({"reject": True}), flush=True)
        continue
    log = io.StringIO(newline="")
    csv.writer(log, lineterminator="\n").writerow([user, comment, "login"])
    print(json.dumps({"text": log.getvalue()}), flush=True)
