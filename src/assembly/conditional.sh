#!/usr/bin/env bash
# Test the definition slice only. Never build Bound.lean in this directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?set absolute module paths for the Mathlib subset and checked Roll336 plus Join336}"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
out=$(mktemp -d "${TMPDIR:-/tmp}/q7-conditional.XXXXXXXX")
echo "Conditional test directory $out"
cp "$here"/{Assemble,BoardBridge}.lean "$here"/make_slice.py "$here"/../../UPSTREAM.lock "$out/"
cp "$here"/../three/roll336/Stage336.lean "$out/"
cp "$1" "$out/SnakeInBox.snake_small_dimensions.R1.lean"
cp "$2" "$out/SnakeInTheBox.lean"
sed '1cimport PinnedSlice' "$here/BoardTarget.lean" > "$out/BoardTarget.lean"
cd "$out"
python3 make_slice.py
export LEAN_PATH="$out:$LEAN_PATH"
for m in PinnedSlice Assemble BoardBridge BoardTarget Stage336; do
  lean -j1 -M 3150 -s65536 -o "$m.olean" "$m.lean" | tee "$m.log"
done
