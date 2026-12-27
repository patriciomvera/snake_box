#!/usr/bin/env bash
# Local verification with exact pending ancestors staged; no submissions, no workflow dispatches.
set -euo pipefail
[[ $# == 3 ]] || { echo "Usage: $0 PINNED_OMA_CHECKOUT WARM_PINNED_FC_CHECKOUT EMPTY_RESULT_DIRECTORY"; exit 64; }
oma=$(realpath "$1"); export OMA_FC=$(realpath "$2")
mkdir -p "$3"; result=$(realpath "$3")
pkg=$(cd "$(dirname "$0")" && pwd)
test ! -e "$result/stage"
(cd "$pkg"; sha256sum -c SHA256SUMS)
omaPin=26b4f6bc54ca49aa93a9f51111849daac01d9519
fcPin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$oma" rev-parse HEAD)" = "$omaPin"
test "$(git -C "$OMA_FC" rev-parse HEAD)" = "$fcPin"
lean --version | grep -F "version 4.33.1"
(cd "$oma"; sha256sum -c <<'SUMS'
94de7ad03c0ac93716a859b4053379bd899a6c380af38ecccdfb4434e1b2df8d  tools/check.sh
70e3658c0e428ed840c2f5e7a595307d78a85611e0a955880504933cd3c2bc22  tools/lint.py
SUMS
)
# The caller provides an already pinned and warm FC dependency checkout. Never retry a cold build automatically.
(cd "$OMA_FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox)
mkdir -p "$result/stage/"{reductions,proofs,tools,data}
cp "$pkg"/ancestry/*.lean "$result/stage/reductions/"
cp "$pkg"/candidate/reductions/*.lean "$result/stage/reductions/"
cp "$pkg"/candidate/proofs/*.lean "$result/stage/proofs/"
for f in check.sh lint.py oma_stage.lean oma_guard.lean oma_audit.lean large_proofs.txt; do cp "$oma/tools/$f" "$result/stage/tools/"; done
for f in catalog.json twins.json; do cp "$oma/data/$f" "$result/stage/data/"; done
git -C "$oma" ls-tree -r --name-only "$omaPin" > "$result/base-paths.txt"
export OMA_LINT_BASE_FILES="$result/base-paths.txt"
unset OMA_LINT_BASE OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
cd "$result/stage"
for f in "$pkg"/candidate/reductions/*.lean "$pkg"/candidate/proofs/*.lean; do
 rel="${f#"$pkg"/candidate/}"; n=$(basename "$rel")
 bash tools/check.sh "$rel" "$result/$n.verdict.json" > "$result/$n.log" 2>&1 || { cat "$result/$n.verdict.json"; exit 1; }
 cat "$result/$n.verdict.json"
done
