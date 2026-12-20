#!/bin/bash
set -euo pipefail
ulimit -s 65536
k=$1
log=$2.log
test ! -e "$log"
export LEAN_PATH=$PWD
if test ! -f BatchBase.olean; then
  lean -j1 -o BatchBase.olean BatchBase.lean >BatchBase.log 2>&1 || { cat BatchBase.log; exit 1; }
fi
if [[ "$k" == Y* ]];then python3 -B altSeven.py; else python3 -B batches.py; fi
test ! -e "Batch$k.olean"
python3 "$L/../shared-counts/guard.py" 1500 python3 -B -u batchrun.py "$k" >"$log" 2>&1 || { tail -25 "$log"|cut -c1-190;exit 1; }
tail -4 "$log"
