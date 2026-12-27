#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?set LEAN_PATH to the verified absolute module paths}"
python3 expand.py
lean checked/PrintBank.lean | diff -u bank.txt -
{
  cat additional.txt
  awk -F '\t' '$4=="C3Affine.transferred"{print $2, $3}' coverage.tsv
} | diff -u - <(lean checked/PrintAffine.lean)
{
  awk -F '\t' '$4=="C3Low.additional"{print $2}' low.tsv
  awk -F '\t' '$4=="C3Low.transferred"{print $2, $3}' low.tsv
} | diff -u - <(lean checked/PrintLow.lean)
