#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
sha256sum --quiet -c SHA256SUMS
work=$(mktemp -d)
cp Spec.lean RowCut.lean Group.lean RowApplication.lean "$work/"
cd "$work"
unset LEAN_SRC_PATH
export LEAN_PATH="$work"
for m in Spec RowCut Group RowApplication; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" 2>&1 |tee "$m.log"
  if grep -Eq 'sorryAx|uses .sorry.|error[:(]' "$m.log"; then exit 1; fi
done
for m in RowCut RowApplication;do grep -Fx 'OMA guard: ok' "$m.log";done
for t in OMA.solution reducedFour;do
  grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" RowApplication.log
done
echo "Evidence in $work"
