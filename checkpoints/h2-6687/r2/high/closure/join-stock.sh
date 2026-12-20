#!/bin/bash
set -euo pipefail
k=$1
if [[ $k == Five ]];then
 batches=(Batch{A,B,C,D,E,F,G} BatchJoin)
else
 [[ $k == Seven ]]
 batches=(BatchY{1,2,3,4,Join})
fi
for name in BatchBase "${batches[@]}";do
 cp "$name".olean* "$name".ir* assembled/
done
cp "Joined$k.lean" "assembled/Api$k.lean"
cp "generated/Audit$k.lean" assembled/
(cd assembled; bash ../stock.sh Api$k Audit$k)
for m in Api$k Audit$k;do
 test "$(grep -c '^OMA guard: ok$' "assembled/$m.log")" = 3
 test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "assembled/$m.log")" = 3
done
echo "Stock downstream checked $k."
