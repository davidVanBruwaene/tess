#!/usr/bin/env bash
# The README quotes the demo's output. Prose transcribed from a program drifts from it;
# this refuses when it has. Every non-blank line of the Quick look block must appear in
# the real output, compared on collapsed whitespace.
set -uo pipefail
cd "$(dirname "$0")/.."
dune build 2>/dev/null || { echo "check-readme: build failed"; exit 2; }
dune exec example/demo.exe 2>/dev/null > /tmp/tess-demo-actual.txt || { echo "check-readme: demo failed"; exit 2; }
python3 - "$PWD" <<'PY'
import re, sys, os
root = sys.argv[1]
rd = open(os.path.join(root, "README.md")).read()
m = re.search(r'## Quick look\n\n```\n(.*?)```', rd, re.S)
if not m:
    print("check-readme: FAILED -- no Quick look block found"); sys.exit(1)
actual = open("/tmp/tess-demo-actual.txt").read()
norm = lambda x: re.sub(r'\s+', ' ', x).strip()
act = {norm(l) for l in actual.split("\n") if norm(l)}
bad = [l for l in m.group(1).split("\n")
       if norm(l) and not norm(l).startswith("$ dune") and norm(l) not in act]
for b in bad:
    print("  README claims output the demo does not produce:", b.strip()[:90])
print("check-readme: FAILED" if bad else "check-readme: PASSED")
sys.exit(1 if bad else 0)
PY
