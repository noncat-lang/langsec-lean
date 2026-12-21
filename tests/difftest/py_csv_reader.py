"""Consumer adapter: Python's csv.reader on a file opened with newline=''."""
import csv
import io
import json
import sys

for line in sys.stdin:
    text = json.loads(line)["text"]
    try:
        toks = []
        for row in csv.reader(io.StringIO(text, newline="")):
            toks += [["field", f] for f in row] + [["eor", ""]]
        print(json.dumps({"tokens": toks}), flush=True)
    except csv.Error:
        print(json.dumps({"reject": True}), flush=True)
