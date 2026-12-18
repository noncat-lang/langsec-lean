"""Adapter for `lake exe difftest`: usage: python3 adapter.py escape_literal | is_page_number"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import app  # noqa: E402

function = sys.argv[1]
for line in sys.stdin:
    value = json.loads(line)["input"]
    if function == "escape_literal":
        answer = {"output": app.escape_literal(value)}
    elif function == "is_page_number":
        answer = {"accept": app.is_page_number(value)}
    else:
        sys.exit(f"unknown function: {function}")
    print(json.dumps(answer), flush=True)
