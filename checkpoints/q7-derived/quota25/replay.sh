#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Output directory $out"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu'
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
cp "$src"/../halves/Common13.lean .
cp "$src"/../middle26/Spec.lean Spec25.lean
cp "$src"/../middle26/{QDefs,QBase,Kernel,Sound,Light}.lean .
cp "$src"/{Capacity,Quota,Both,Outer,Force,Link,Sweep,Debt,Round25,Run25,Out25_00}.lean .
for m in Common13 QDefs QBase Kernel Sound Light Capacity Quota Both Outer Force Link Sweep Debt Round25 Run25 Out25_00; do
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { tail -30 "$m.log"; exit 1; }
done
grep -F "'Cert26.L.Pair25.pairedQuota' depends on axioms: [propext, Classical.choice, Quot.sound]" Both.log
while read -r m; do
  if [[ $m != Spec25 ]]; then cp "$src/$m.lean" .; fi
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { tail -30 "$m.log"; exit 1; }
  if [[ "$m" == Out25_* ]]; then
    grep -F "'Cert26.L.Pair25.outer${m#Out25_}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$m.log"
  fi
done < "$src/more.txt"
grep -F "'Q6TwoAxis.Mid25.cover25' depends on axioms: [propext, Classical.choice, Quot.sound]" Cover25.log
for pair in All25:all25 Applied25:applied25 End25:markEnds; do
  grep -F "'Cert26.L.Pair25.${pair#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "${pair%:*}.log"
done
grep -F "'Q6TwoAxis.Mid25.excludeA' depends on axioms: [propext, Classical.choice, Quot.sound]" ExcludeA.log
grep -F "'Cert26.L.Pair25.lands25' depends on axioms: [propext, Classical.choice, Quot.sound]" Bank25.log
grep -F "'Q6TwoAxis.Mid25.fromMenu' depends on axioms: [propext, Classical.choice, Quot.sound]" Routed25.log
grep -F "'Q6TwoAxis.Mid25.route278' depends on axioms: [propext, Classical.choice, Quot.sound]" Seal278.log
grep -F "'Q6TwoAxis.Mid25.route2415919113' depends on axioms: [propext, Classical.choice, Quot.sound]" GridEnd.log
grep -F "'Q6TwoAxis.Mid25.assemble25' depends on axioms: [propext, Classical.choice, Quot.sound]" ExactAssembly25.log
grep -F "'Q6TwoAxis.Mid25.chartApplication' depends on axioms: [propext, Classical.choice, Quot.sound]" ChartApplication.log
