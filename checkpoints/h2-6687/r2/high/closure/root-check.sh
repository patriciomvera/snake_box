#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
test -s upper.ok
sha256sum --quiet -c upper.ok
(cd lower;sha256sum --quiet -c ApiFour.sha256 ApiThree.sha256 ApiParent.sha256 sources.sha256)
python3 -B lower/check-upstream.py "$L"
out=$(mktemp -d)/root
echo "$out"
export OUT=$out UPPER="$here/assembled" MATH_ROOT="$L/local-base/bobjs"
bash lower/downstream-split.sh all
for x in ApiLower LowerCheck ParentCheck Bound AuditBound;do
 cp "$out/$x.log" "lower/checked-$x.log"
done
grep -Fx "'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]" lower/checked-AuditBound.log
grep -Fx "'verifiedH2' depends on axioms: [propext, Classical.choice, Quot.sound]" lower/checked-Bound.log
sha256sum lower/checked-*.log > bound.ok
