# A whole site (--site): a URL nested in HTML. With the argument "swapped", the program
# writes the two values in the other order.
import html
import json
import sys
from urllib.parse import quote_plus


def link(query: str, title: str) -> str:
    return '<a href="' + html.escape("/search?lang=en&q=" + quote_plus(query)) + '">' + html.escape(title) + "</a>"


for line in sys.stdin:
    query, title = json.loads(line)["inputs"]
    text = link(title, query) if "swapped" in sys.argv else link(query, title)
    print(json.dumps({"text": text}), flush=True)
