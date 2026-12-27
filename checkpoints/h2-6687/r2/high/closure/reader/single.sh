#!/bin/bash
set -euo pipefail
ulimit -s 65536
log=$2.log
test ! -e "$log"
python3 "$L/../shared-counts/guard.py" 1900 python3 -B -u native.py "$1" >"$log" 2>&1 || { tail -16 "$log"|cut -c1-175; exit 1; }
tail -16 "$log"
