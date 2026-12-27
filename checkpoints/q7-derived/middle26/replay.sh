#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Output directory $out"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu'
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
while read -r name; do
  if [[ "$name" == Common13 ]]; then
    cp "$src/../halves/Common13.lean" .
  else
    cp "$src/$name.lean" .
  fi
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { tail -30 "$name.log"; exit 1; }
done < "$src/order.txt"
grep -F "'middle26' depends on axioms: [propext, Classical.choice, Quot.sound]" Close.log
