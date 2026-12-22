# A whole site (--site): a MySQL query with a checked name and an escaped string.
import json
import re
import sys


def events(lookup: str, name: str) -> str:
    if re.fullmatch(r"[\w\-_()]+", lookup) is None:
        raise ValueError("invalid lookup")
    escaped = name.replace("\\", "\\\\").replace("'", "\\'")
    return "SELECT EXTRACT(" + lookup + " FROM `created`) FROM `events` WHERE `name` = '" + escaped + "'"


for line in sys.stdin:
    lookup, name = json.loads(line)["inputs"]
    try:
        answer = {"text": events(lookup, name)}
    except ValueError:
        answer = {"reject": True}
    print(json.dumps(answer), flush=True)
