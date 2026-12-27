#!/bin/bash
# Use only an existing restored historical cache. No job generator or proof replay.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to the restored absolute paths}"
lean --version | grep 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
w=$(mktemp -d)
probe() {
  local m=$1 decl=$2 n=$3
  printf 'import %s\nexample : SnakeCross3Completion.LowerTotalBlocked %s := SnakeQ7Assembly.%s\n#print axioms SnakeQ7Assembly.%s\n' "$m" "$n" "$decl" "$decl" > "$w/Probe.lean"
  if lean -j1 "$w/Probe.lean" > "$w/$m.log" 2>&1 &&
    grep -Fx "'SnakeQ7Assembly.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$w/$m.log"; then
    return 0
  fi
  head -4 "$w/$m.log"
  return 1
}
failed=0
probe Cross3Near25Complete crossing3_heavy25_blocked 25 || failed=1
probe Cross3Heavy24Closed crossing3_heavy24_blocked 24 || failed=1
exit "$failed"
