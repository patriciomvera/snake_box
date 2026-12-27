#!/bin/bash
# Stock Lean consumes only the exported interfaces and the public Mathlib slice.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
: "${MATH_ROOT:?absolute restored BoardMath bobjs directory}"
: "${UPPER:?absolute directory of checked stock high modules}"
: "${OUT:?fresh directory for this replay}"
mkdir "$OUT"
cd "$OUT"
export MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1 LEAN_PATH=$PWD:$MATH_ROOT
unset LEAN_SRC_PATH
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
mode=${1:-all}
copyobj () {
  local f=$1/$2
  cp "$f".olean* "$f".ir* .
}
run () {
  local m=$1
  cp "$here/$m.lean" .
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" 2>&1 |tee "$m.log"
  if grep -E 'sorryAx|uses .sorry.|error:' "$m.log";then exit 1;fi
  if [[ $m != PublicSlice ]];then
    grep -Fx 'OMA guard: ok' "$m.log"
    grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log"
  fi
}
copyobj "$UPPER" Spec
run PublicSlice
if [[ $mode == parent || $mode == all ]];then
  copyobj "$here" ApiParent
  run ParentCheck
fi
if [[ $mode == lower || $mode == all ]];then
  if [[ -e $here/ApiThree.sha256 && -e $here/ApiFour.sha256 ]];then
    copyobj "$here" ApiThree
    copyobj "$here" ApiFour
    cp "$here/JoinLower.lean" ApiLower.lean
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ApiLower.olean ApiLower.lean 2>&1 |tee ApiLower.log
    grep -Fx 'OMA guard: ok' ApiLower.log
    grep -F "'lowerMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]" ApiLower.log
  else
    copyobj "$here" ApiLower
  fi
  run LowerCheck
fi
if [[ $mode == all ]];then
  for m in Minimum Five Six Seven Repeated Distinct Residual HighClosed;do copyobj "$UPPER" "$m";done
  run Bound
  run AuditBound
  grep -F 'checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50' AuditBound.log
else
  [[ $mode == parent || $mode == lower || $mode == slice ]]
fi
