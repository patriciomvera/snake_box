#!/bin/bash
set -euo pipefail
for k in Six Seven Five;do
 if test -s "result$k-v5/opened.txt";then
  cp Api$k.olean* Api$k.ir* assembled/
 else
  test -s "assembled/Api$k.olean"
 fi
done
cp generated/{HighClosed,AuditUpper}.lean assembled/
cd assembled
bash ../stock.sh HighClosed AuditUpper
for m in HighClosed AuditUpper;do
 n=11
 if [[ $m == AuditUpper ]];then n=1;fi
 test "$(grep -c '^OMA guard: ok$' "$m.log")" = "$n"
 test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = "$n"
done
cat AuditUpper.log
