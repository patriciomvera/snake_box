#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Output directory $out"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu'
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
while read -r name; do
  cp "$src/$name.lean" .
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { tail -40 "$name.log"; exit 1; }
done < "$src/order.txt"
grep -F "'Q6TwoAxis.Pair26.classify13' depends on axioms: [propext, Classical.choice, Quot.sound]" Class.log
if [[ $# == 1 ]]; then
  case "$1" in C2|C3) ;; *) exit 2 ;; esac
  while read -r name; do
    cp "$src/$1/$name.lean" .
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { tail -40 "$name.log"; exit 1; }
  done < "$src/$1/order.txt"
  tail -1 "Close${1:1}.log"
fi
