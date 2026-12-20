#!/bin/bash
# Stock Linux Lean. Only the public interfaces of the per-case proof modules
# and the Lean-built reduction tree are on this search path.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
sha256sum --quiet -c SHA256SUMS
work=$(mktemp -d)
echo "Isolated worktree $work"
python3 makeAssembly.py "$work" source
for k in Five Six Seven; do
  if test -s "objects/Api$k.olean";then
    cp objects/Api$k.olean* objects/Api$k.ir* "$work/"
  fi
done
cp stock.sh "$work/"
cd "$work"
unset LEAN_SRC_PATH
export LEAN_PATH=$PWD LEAN_NUM_THREADS=1
bash stock.sh Spec Minimum Five Six Seven Repeated Distinct Residual
audit() {
  local m=$1 count=$2
  bash stock.sh "$m"
  test "$(grep -c '^OMA guard: ok$' "$m.log")" = "$count"
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = "$count"
  grep -E "^'[^']+' depends on axioms:" "$m.log"
}
for m in Five Six Seven;do
  if test -s "Api$m.olean";then audit "Audit$m" 3; else echo "OPEN $m";fi
done
if test -s ApiFive.olean && test -s ApiSix.olean && test -s ApiSeven.olean;then
  audit HighClosed 11
  audit AuditUpper 1
  grep -F 'upperMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2' AuditUpper.log
  echo 'Local R2.H2 verified.'
fi
