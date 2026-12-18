#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lock="$here/../../UPSTREAM.lock"
pin() { awk -v key="$1" '$1 == key {print $2}' "$lock"; }
verify() { printf '%s  %s\n' "$(pin "$1")" "$2" | sha256sum -c -; }
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
verify reduction_sha256 "${1:?provide the original reduction source}"
verify formal_conjectures_target_sha256 "${2:?provide FormalConjectures/Wikipedia/SnakeInTheBox.lean}"
test "$(git -C "${3:?provide the pinned mathlib checkout}" rev-parse HEAD)" = "$(pin mathlib_rev)"
test -z "$(git -C "$3" status --porcelain --untracked-files=no)"
: "${LEAN_PATH:?set the absolute paths of the pinned dependencies and case objects}"
out=$(mktemp -d "${TMPDIR:-/tmp}/q7-check.XXXXXXXX")
echo "Audit directory $out"
cp "$here"/{Assemble,BoardBridge,BoardTarget,AfterThree,Bound,Audit}.lean "$out/"
cp "$1" "$out/Reduction.lean"
cd "$out"
mkdir OMAReductions
mv Reduction.lean OMAReductions/R_SnakeInBox_snake_small_dimensions_R1.lean
export LEAN_PATH="$out:$LEAN_PATH"
for m in OMAReductions/R_SnakeInBox_snake_small_dimensions_R1 Assemble BoardBridge BoardTarget AfterThree Bound; do
  lean -s65536 -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
done
lean -s65536 -j1 Audit.lean | tee audit.log
grep -Fx "'OMA.R_SnakeInBox_snake_small_dimensions_R1.q7_bound' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
