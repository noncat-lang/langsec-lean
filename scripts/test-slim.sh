#!/usr/bin/env bash
# Integration test with a Slim app (tests/consumer/slim) that writes HTML with Twig and
# builds queries for SQLite with string concatenation. Checks the verdicts of its model
# (tests/consumer/Consumer/Slim.lean), difftests Twig's escaping and the app's use of
# PDO::quote against their guards, then starts the app and sends real requests:
#
# * each counterexample, sent to its page or query, must give the text lake exe check
#   reports, and html5lib must see another tree (SQLite: other rows) than for a harmless
#   value;
# * for each proved page, attack values must give exactly the tree of a harmless request,
#   with the value in its place; for the proved query, exactly the orders of that customer.
#
# Needs PHP with pdo_sqlite, Composer, and html5lib (pip install html5lib).
set -uo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
slim="$root/tests/consumer/slim"
fail=0

composer install --working-dir="$slim" --no-interaction --no-progress --quiet \
  || { echo "FAIL composer install"; exit 1; }

cd "$root/tests/consumer"
lake build --wfail >/dev/null || { echo "FAIL lake build in tests/consumer"; exit 1; }
report=$(lake exe check --json Consumer.Slim || true)

expect() {
  local decl=$1 hole=$2 function=$3
  if ! lake exe difftest --max-mismatches 1 Consumer.Slim "Consumer.Slim.$decl" "$hole" -- \
      php "$slim/adapter.php" "$function" >/dev/null 2>&1; then
    echo "FAIL difftest $decl hole $hole against the app ($function)"
    fail=1
  fi
}
expect search 0 escape
expect search 1 escape
expect customer 0 quote

log=$(mktemp)
port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
php -S "127.0.0.1:$port" -t "$slim/public" "$slim/public/index.php" >"$log" 2>&1 &
app=$!
trap 'kill $app 2>/dev/null; rm -f "$log"' EXIT
for _ in $(seq 1 60); do
  grep -q 'Development Server .* started' "$log" && break
  kill -0 $app 2>/dev/null || break
  sleep 0.25
done
grep -q 'Development Server .* started' "$log" || { echo "FAIL the app did not start"; cat "$log"; exit 1; }

python3 - "$port" "$report" <<'PY' || fail=1
import json, re, sys, urllib.error, urllib.parse, urllib.request
import html5lib

port, reports = sys.argv[1], {r["decl"].split(".")[-1]: r for r in json.loads(sys.argv[2])}
expected = {"search": "proved", "profile": "proved", "widget": "counterexample",
            "comment": "counterexample", "badge": "counterexample", "website": "not-proved",
            "customer": "proved", "find": "counterexample"}
got = {k: r["status"] for k, r in reports.items()}
if got != expected:
    print(f"FAIL check Consumer.Slim: {got}, expected {expected}")
    sys.exit(1)

parameter = {"search": "q", "profile": "name", "widget": "name", "comment": "text", "badge": "label",
             "customer": "q", "find": "q"}
scripts = {"profile", "widget"}
attacks = ["<script>alert(1)</script>", "\" onmouseover=\"alert(1)", "' onmouseover='alert(1)",
           "</script><script>alert(1)</script>", "<!--<script>", "\";alert(1);//", "\\", "\u2028",
           "&lt;b&gt;", "</p><p>", "Grüße € 😀", "' OR 1=1 -- ", "O'Brien", ""]
ok = True

def fail(message):
    global ok
    print("FAIL " + message)
    ok = False

def get(site, value):
    query = urllib.parse.urlencode({parameter[site]: value})
    with urllib.request.urlopen(f"http://127.0.0.1:{port}/{site}?{query}") as r:
        return r.read().decode("utf-8")

def value_of(js):
    """The string that `var user = "...";` assigns; None for another script."""
    m = re.fullmatch(r'var user = ("(?:[^"\\]|\\.)*");', js, re.S)
    return m and json.loads(m[1])

def tree(html, script=False):
    doc = html5lib.parse(html, namespaceHTMLElements=False)
    return [(e.tag, sorted(e.attrib.items()),
             ("js", value_of(e.text or "")) if script and e.tag == "script" else e.text or "",
             e.tail or "") for e in doc.iter()]

def substitute(t, old, new):
    sub = lambda x: x.replace(old, new) if isinstance(x, str) else \
        tuple(map(sub, x)) if isinstance(x, tuple) else x
    return [(tag, [(k, sub(v)) for k, v in attrs], sub(text), sub(tail))
            for tag, attrs, text, tail in t]

for site, r in reports.items():
    if site not in parameter or site in ("customer", "find"):
        continue
    base = tree(get(site, "QQQ"), site in scripts)
    if r["status"] == "counterexample":
        # The hole of a nested site holds the whole script.
        value = value_of(r["value"]) if site in scripts else r["value"]
        html = get(site, value)
        if html != r["query"]:
            fail(f"{site}: the app gives {html!r}, check reports {r['query']!r}")
        if tree(html, site in scripts) == substitute(base, "QQQ", value):
            fail(f"{site}: html5lib sees no injection in {html!r}")
    elif r["status"] == "proved":
        for a in attacks:
            html = get(site, a)
            if tree(html, site in scripts) != substitute(base, "QQQ", a):
                fail(f"{site}: {a!r} gives {html!r}")

# The queries. A value names at most the orders of one customer or item.
orders = [["Ada", "lamp"], ["O'Brien", "desk"], ["Grüße \\", "chair"]]
for a in attacks + [c for c, _ in orders]:
    r = json.loads(get("customer", a))
    if r["rows"] != [o for o in orders if o[0] == a]:
        fail(f"customer: {a!r} gives {r}")
try:
    fail(f"customer: a NUL gives {get('customer', 'Ada' + chr(0))}")
except urllib.error.HTTPError:
    pass
value = reports["find"]["value"]
r = json.loads(get("find", value))
if r["sql"] != reports["find"]["query"]:
    fail(f"find: the app runs {r['sql']!r}, check reports {reports['find']['query']!r}")
if r["rows"] != orders or json.loads(get("find", "lamp"))["rows"] != orders[:1]:
    fail(f"find: {value!r} gives {r['rows']}, not every order")
sys.exit(0 if ok else 1)
PY

[ "$fail" -eq 0 ] && echo "slim: all outcomes as expected"
exit "$fail"
