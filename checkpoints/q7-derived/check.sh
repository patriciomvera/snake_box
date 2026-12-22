#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 ../q7-twenty-ledger/verify.py
python3 reconcile.py
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
dst=$(mktemp -d)
cp Definitions.lean Matches.lean DefEq.lean "$dst"
(
  cd "$dst"
  export LEAN_PATH="$dst" LEAN_NUM_THREADS=1
  lean -j1 -o Definitions.olean Definitions.lean
  lean -j1 Matches.lean > matches.log
  lean -j1 DefEq.lean > comparison.log
)
cmp matches.log "$dst/matches.log"
cmp comparison.log "$dst/comparison.log"
cat matches.log
tail -1 comparison.log
