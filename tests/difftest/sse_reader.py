"""Consumer adapter: server-sent events as the HTML standard reads them (9.2.6), for the
fields event and data. An event at the end without an empty line is rejected."""
import json
import re
import sys


def read(text):
    lines = re.split(r"\r\n|\r|\n", text)
    if lines.pop() != "":
        return None  # the last line has no end
    toks, name, data = [], None, None
    for line in lines:
        if line == "":
            if data is not None:
                toks += [["event", name]] if name is not None else []
                toks.append(["data", "\n".join(data)])
            name, data = None, None
            continue
        field, _, value = line.partition(":")
        value = value.removeprefix(" ")
        if field == "event":
            name = value
        elif field == "data":
            data = (data or []) + [value]
    return None if name is not None or data is not None else toks


for line in sys.stdin:
    t = read(json.loads(line)["text"])
    print(json.dumps({"reject": True} if t is None else {"tokens": t}), flush=True)
