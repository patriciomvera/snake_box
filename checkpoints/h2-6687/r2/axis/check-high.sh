#!/bin/bash
# One native check on a separate machine once the bank and the R2 slice are restored.
set -euo pipefail
cd "$(dirname "$0")"
: "${BANK:?expanded, hash-verified higher bank}" "${R2:?absolute path of the verified lts-counts directory}"
[[ "$BANK" = /* && "$R2" = /* ]]
lean --version |grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
for m in FinalFive FinishSix FinalSeven; do test -s "$BANK/$m.olean"; done
(cd "$R2" && sha256sum --quiet -c units/restore/local-checks.sha256)
cmp AxisAdapter.lean "$R2/units/diag/AxisAdapter.lean"
d=$(mktemp -d)
cp "$R2/verified/Root.olean" "$R2/units/diag/AxisAdapter.olean" HighApplication.lean "$d/"
export LEAN_PATH="$d:$R2/../shared-counts/diagnostic:$R2/../shared-counts/private-defs:$R2/local-base/bobjs:$BANK"
cd "$d"
ulimit -s 65536
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o HighApplication.olean HighApplication.lean 2>&1 |tee high.log
if grep -Eq 'sorryAx|uses .sorry.|error[:(]' high.log; then exit 1; fi
grep -Fx 'OMA guard: ok' high.log
grep -Fx "'upperMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]" high.log
echo "Evidence in $d"
