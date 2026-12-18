"""Adapter for `lake exe difftest`: calls one function of app.py per input line.

usage: python3 adapter.py escape_sql_string | is_valid_id
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import app  # noqa: E402

function = sys.argv[1]

for line in sys.stdin:
    value = json.loads(line)["input"]
    if function == "escape_sql_string":
        answer = {"output": app.escape_sql_string(value)}
    elif function == "is_valid_id":
        answer = {"accept": app.is_valid_id(value)}
    else:
        sys.exit(f"unknown function: {function}")
    print(json.dumps(answer), flush=True)
