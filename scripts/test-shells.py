#!/usr/bin/env python3
"""Compare the shell model with real shells.

Reads the cases of `lake exe shell-cases` from stdin. For each case the model
predicts, runs the text with `<shell> -c` after defining `printargs` as a
function that prints the number of its arguments and the arguments, each
followed by NUL, and checks that the
arguments are exactly the model's words. Shells: the arguments, default
`dash bash`.

The commands run with an empty PATH in a temporary directory, so a text the
model got wrong cannot run programs. Exit code 0 if every shell agrees with
every prediction, 1 otherwise.
"""

import json
import shutil
import subprocess
import sys
import tempfile
from collections import Counter

PRELUDE = "printargs() { printf '%s\\0' \"$#\" \"$@\"; }\n"


def run(shell, text, cwd):
    try:
        p = subprocess.run([shell, "-c", PRELUDE + text], capture_output=True,
                           env={"PATH": ""}, cwd=cwd, timeout=10)
    except ValueError:  # NUL in the text: cannot be passed as an argument
        return None
    if p.returncode != 0:
        return None
    out = p.stdout.decode("utf-8", errors="surrogateescape")
    fields = out.split("\0")[:-1]
    if not fields or int(fields[0]) != len(fields) - 1:
        return None
    return fields[1:]


def main():
    names = sys.argv[1:] or ["dash", "bash"]
    shells = []
    for s in names:
        path = shutil.which(s)
        if path is None:
            print(f"shells: {s} not found")
            return 1
        shells.append(path)
    cases = [json.loads(line) for line in sys.stdin]
    stats = Counter()
    mismatches = []
    with tempfile.TemporaryDirectory() as cwd:
        for shell in shells:
            for case in cases:
                text, expect = case["text"], case["expect"]
                if expect == "reject":
                    got = run(shell, text, cwd) if "\0" not in text else None
                    stats[(shell, "model rejects, shell " +
                           ("rejects" if got is None else "accepts"))] += 1
                    continue
                got = run(shell, text, cwd)
                if got == expect:
                    stats[(shell, "agree")] += 1
                else:
                    stats[(shell, "MISMATCH")] += 1
                    mismatches.append((shell, text, expect, got))
    for (shell, outcome), n in sorted(stats.items()):
        print(f"{shell:14} {outcome}: {n}")
    for shell, text, expect, got in mismatches[:30]:
        print(f"MISMATCH {shell}: {text!r}")
        print(f"    model: {expect}")
        print(f"    shell: {got}")
    if mismatches:
        print(f"shells: {len(mismatches)} mismatches")
        return 1
    print(f"shells: the model agrees with {', '.join(shells)} on every case")
    return 0


if __name__ == "__main__":
    sys.exit(main())
