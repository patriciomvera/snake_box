#!/bin/bash
# Clean consumer. No private case banks, producer or reader executable.
set -euo pipefail
cd "$(dirname "$0")"
pkg=$PWD
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
sha256sum --quiet -c SHA256SUMS
mode=${1:-full}
case "$mode" in
  full)
    : "${MATH_ROOT:?Use bash replay.sh /absolute/BoardMath.tar.zst, set MATH_ROOT, or pass --high-only}"
    [[ $MATH_ROOT == /* ]]
    (cd "$MATH_ROOT"; sha256sum --quiet -c "$pkg/lower/mathlib.sha256")
    (cd lower; sha256sum --quiet -c sources.sha256 ApiThree.sha256 ApiFour.sha256 ApiParent.sha256)
    ;;
  --high-only) ;;
  *) echo "usage: bash verify.sh [--high-only]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
echo "Isolated worktree $work"
python3 -B makeAssembly.py "$work" source
cp stock.sh "$work/"
cp objects/* "$work/"
cp applications/*.lean "$work/"
cd "$work"
unset LEAN_SRC_PATH
export LEAN_PATH=$PWD LEAN_NUM_THREADS=1
bodies=()
for obj in *.olean;do
  if [[ "$obj" != BatchBase.olean ]];then bodies+=("${obj%.olean}");fi
done
if [[ $mode == full ]]; then
  for m in ApiThree ApiFour ApiParent; do bodies+=("$pkg/lower/$m"); done
fi
lean -j1 --run Inspect.lean "${bodies[@]}" > inspected.txt
if grep -E 'sorryAx|uses .sorry.|error[:(]' inspected.txt;then exit 1;fi
echo "Read private proof bodies for ${#bodies[@]} interfaces."
bash stock.sh Spec Minimum Five Six Seven Repeated Distinct Residual
audit() {
  local m=$1 count=$2
  bash stock.sh "$m"
  test "$(grep -c '^OMA guard: ok$' "$m.log")" = "$count"
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = "$count"
  grep -E "^'[^']+' depends on axioms:" "$m.log"
}
for m in Batch*olean; do
  [[ -e $m && $m != BatchBase.olean && $m != *Join.olean ]] || continue
  m=${m%.olean}
  bash stock.sh "Audit$m"
  test "$(grep -c 'public theorem verified' "Audit$m.lean")" = "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "Audit$m.log")"
done
for m in Five Six Seven;do
  if [[ -e Joined$m.lean ]]; then
    cp Joined$m.lean Api$m.lean
    audit "Api$m" 3
  fi
  if test -s "Api$m.olean";then audit "Audit$m" 3; else echo "OPEN $m";exit 1;fi
done
if test -s ApiFive.olean && test -s ApiSix.olean && test -s ApiSeven.olean;then
  audit HighClosed 11
  audit AuditUpper 1
  grep -F 'upperMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2' AuditUpper.log
  echo 'Local R2.H2 verified.'
fi
test -s HighClosed.olean
test -s AuditUpper.olean
if [[ $mode == full ]]; then
  UPPER="$work" OUT="$work/combined" bash "$pkg/lower/downstream-split.sh" all
  grep -Fx "'verifiedH2' depends on axioms: [propext, Classical.choice, Quot.sound]" combined/Bound.log
  grep -Fx "'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]" combined/AuditBound.log
  echo 'Verified the local H2 application on the pinned definition slice.'
fi
