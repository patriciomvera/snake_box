#!/bin/bash
# Run inside restored resume/next/Seven on a Linux filesystem with 40 GiB free.
set -euo pipefail
w=$PWD
lean --version | grep 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
sha256sum --quiet -c Core.sha256 SevenParents.ok
t=$(mktemp -d "$PWD/restored.XXXXXX")
cd "$t"
unzip -q "$w/../../../Higher-base.zip" -d base
(cd base;sha256sum --quiet -c BASE.sha256)
export LEAN_PATH="$t:$t/base/objects"
while read -r h size ar sh rel;do
 m=${rel##*/};m=${m%%.*}
 leantar -f -x "$w/foundation/$m.ltar"
 echo "$h  $m.olean"|sha256sum --quiet -c -
done <"$w/foundation.index"
cp "$w"/SevenParents.olean .
for d in "$w"/{U,V}*a*/SEALED;do
 d=${d%/SEALED}
 (cd "$d";sha256sum --quiet -c SEALED)
 for ar in "$d"/*.ltar;do
  leantar -f -x "$ar"
  grep 'olean$' "${ar%.ltar}.record"|sha256sum --quiet -c -
 done
 cp "$d"/*.olean .
done
cp "$w/FinalSeven.lean" .
if [[ ${1:-} = build ]];then lean -j1 -s65536 -o FinalSeven.olean FinalSeven.lean
else (cd "$w";sha256sum --quiet -c FinalSeven.ok);cp "$w/FinalSeven.olean" .;fi
printf 'import FinalSeven\n#check Higher.seven_crossings_impossible\n#print axioms Higher.sevenParents\n#print axioms Higher.seven_crossings_impossible\n' >Audit.lean
lean -j1 -s65536 Audit.lean |tee Audit.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' Audit.log)" = 2
