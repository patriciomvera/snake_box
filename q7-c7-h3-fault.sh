#!/usr/bin/env bash
# Preserve the exact rejection without repeating the proof or changing source.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
src=/workspaces/q7-c4-persistent/c7-h3.E5L0oQn4
test -s "$src/verdict.json" && test -s "$src/check.log"
python3 -I - "$src/verdict.json" <<'PY'
import json,sys
v=json.load(open(sys.argv[1]))
assert v['problem']=='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H3'
assert v['verdict']!='accepted'
print(v['verdict'],v['reason'])
PY
dest=checkpoints/q7-derived/codespace-c7-receipts/H3-rejected-ce2e980f
mkdir -p "$dest"
cp "$src/"{verdict.json,check.log} "$dest/"
printf '%s\n' b96eb474d1d974fd412dfb70e9bff327237544d8 > "$dest/source-revision.txt"
printf '%s\n' ce2e980f23fd8f158d4daa3a7d2d8d17dd526d5037b00dd7a33e7d66e997fa6a > "$dest/source.sha256"
printf '%s\n' 26b4f6bc54ca49aa93a9f51111849daac01d9519 > "$dest/checker-revision.txt"
(cd "$dest"; sha256sum verdict.json check.log source-revision.txt source.sha256 checker-revision.txt > checked.sha256; sha256sum -c checked.sha256)
git add -- "$dest"
git commit -m "Record exact rejected C7 H3 source ce2e980f [skip ci]"
git push origin HEAD:q7-codespace-c4
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/q7-codespace-c4 | cut -f1)"
echo "H3 REJECTION PUBLISHED $(git rev-parse HEAD)"
