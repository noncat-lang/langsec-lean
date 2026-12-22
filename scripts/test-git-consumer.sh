#!/usr/bin/env bash
# Integration test: uses LangSec from a fresh Lake project that requires it by git
# URL, the way another repository would, pinned to a commit that must be pushed.
#
#   scripts/test-git-consumer.sh [REV]
#
# REV defaults to the current commit. The URL defaults to the GitHub repository;
# set LANGSEC_GIT_URL to use another one.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
rev=${1:-$(git -C "$root" rev-parse HEAD)}
url=${LANGSEC_GIT_URL:-https://github.com/noncat-lang/langsec-lean}

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cp "$root/lean-toolchain" "$dir/"
cp "$root/tests/git-consumer/GitConsumer.lean" "$dir/"
cat > "$dir/lakefile.toml" <<TOML
name = "gitconsumer"
defaultTargets = ["GitConsumer"]

[[require]]
name = "langsec"
git = "$url"
rev = "$rev"

[[lean_lib]]
name = "GitConsumer"
TOML

cd "$dir"
echo "git consumer: langsec from $url at $rev"
lake update
lake build --wfail GitConsumer
out=$(lake exe check --json GitConsumer || true)
python3 - "$out" <<'PY'
import json, sys
got = {r["decl"].split(".")[-1]: r["status"] for r in json.loads(sys.argv[1])}
expected = {"findUser": "proved", "archive": "proved", "banner": "counterexample"}
if got != expected:
    print(f"FAIL check: {got}, expected {expected}")
    sys.exit(1)
PY
# The same with the kernel: every proved site and every counterexample is confirmed.
out=$(lake exe check --json --kernel GitConsumer || true)
python3 - "$out" <<'PY'
import json, sys
for r in json.loads(sys.argv[1]):
    checked = r["status"] in ("proved", "counterexample")
    if (r.get("kernel") == "checked") != checked or r.get("kernel") == "failed":
        print(f"FAIL check --kernel: {r}")
        sys.exit(1)
PY
lake exe difftest GitConsumer GitConsumer.archive 0 -- \
  python3 "$root/tests/difftest/shlex_quote.py" >/dev/null \
  || { echo "FAIL difftest GitConsumer.archive"; exit 1; }
echo "git consumer: all outcomes as expected"
