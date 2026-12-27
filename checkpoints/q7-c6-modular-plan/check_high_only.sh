#!/usr/bin/env bash
# Historical application audit; no Mathlib, no private bank rebuild.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
archive=$(realpath "$1")
OUT=$(realpath "$2")
test ! -e "$OUT"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
echo "3f7621a1625194e43afbc7acbc3fea08edc786d9aca32328ac954b6a9a693481  $archive" | sha256sum -c -
mkdir "$OUT"
unzip -q "$archive" -d "$OUT/package"
mkdir "$OUT/tmp"
export TMPDIR="$OUT/tmp"
(cd "$OUT/package"; sha256sum --quiet -c SHA256SUMS; bash verify.sh --high-only) | tee "$OUT/high-only.log"
work=$(sed -n 's/^Isolated worktree //p' "$OUT/high-only.log")
test -d "$work"
# Optional exact child application; no credit for this on OMA.
if [[ ${3:-} == --child-audit ]]; then
  (cd "$work"; export LEAN_PATH=$PWD LEAN_NUM_THREADS=1; unset LEAN_SRC_PATH
    lean -j1 -s65536 "$here/AuditC6Originals.lean") | tee "$OUT/originals.log"
  test "$(grep -cFx 'OMA guard: ok' "$OUT/originals.log")" = 2
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$OUT/originals.log")" = 2
fi
