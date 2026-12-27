#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu'
mkdir -p "${1:?Give a fresh output directory for this revision}"
cd "$1"
export LEAN_PATH="$PWD:${LEAN_PATH:?Provide pinned Mathlib and dependencies}" LEAN_NUM_THREADS=1
python3 "$root/parentH3/order.py" > modules.txt
while read -r m path; do
 if test -s "$m.seal"; then
   cmp "$root/$path" "$m.lean"
   sha256sum --quiet -c "$m.seal"
   continue
 fi
 cp "$root/$path" "$m.lean"
 lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { tail -20 "$m.log"; exit 1; }
 if grep -E 'sorryAx|uses .sorry.|error[:(]' "$m.log";then exit 1;fi
 sha256sum "$m.lean" "$m.olean" "$m.log" >"$m.seal.tmp"
 mv "$m.seal.tmp" "$m.seal"
done <modules.txt
for name in middleFromPrefix OMA.solution exactParent;do
 grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" JoinAudit.log
done
