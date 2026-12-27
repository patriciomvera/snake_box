#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Output directory $out"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu'
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
while read -r path; do
  name=$(basename "$path" .lean)
  cp "$src/$path" .
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { tail -30 "$name.log"; exit 1; }
done < "$src/order.txt"
grep -F "'zero25' depends on axioms: [propext, Classical.choice, Quot.sound]" Close25.log
