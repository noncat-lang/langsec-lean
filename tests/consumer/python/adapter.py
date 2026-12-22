"""Adapter for `lake exe difftest`: usage: python3 adapter.py FUNCTION

FUNCTION is escape_literal or is_page_number (one hole), or a function that builds a
query, for `difftest --site`: find_customer, list_orders or find_order_by_ref.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import app  # noqa: E402

function = sys.argv[1]
for line in sys.stdin:
    request = json.loads(line)
    value = request.get("input")
    if function in ("find_customer", "list_orders", "find_order_by_ref"):
        try:
            answer = {"text": getattr(app, function)(*request["inputs"])}
        except ValueError:
            answer = {"reject": True}
    elif function == "escape_literal":
        answer = {"output": app.escape_literal(value)}
    elif function == "is_page_number":
        answer = {"accept": app.is_page_number(value)}
    else:
        sys.exit(f"unknown function: {function}")
    print(json.dumps(answer), flush=True)
