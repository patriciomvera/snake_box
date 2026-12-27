#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
k=$1; log=$2.log
m="Batch$k"
test -s "$m.olean.private"
grep -F "CHECKED $m $(sha256sum "$m.olean"|cut -d' ' -f1)" "$log"
grep -F 'exit 0 seconds' "$log"
mkdir -p saved
d=$(mktemp -d)
cp BatchBase.olean* BatchBase.ir* "$m".olean* "$m".ir* "Audit$m.lean" "$d"
unset LEAN_SRC_PATH
export LEAN_PATH="$d" LEAN_NUM_THREADS=1
(cd "$d" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "Audit$m.lean") >"$d/check.log" 2>&1 || { head -25 "$d/check.log";exit 1; }
python3 - "$d/check.log" "Audit$m.lean" <<'PY'
import sys,re
from pathlib import Path
log,src=(Path(n).read_text() for n in sys.argv[1:])
assert 'error:' not in log and 'sorry' not in log
assert set(re.findall(r'public theorem (\w+)',src))==set(re.findall(r"'(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",log))
PY
cat "$d/check.log"
cp "$d/check.log" "saved/$m-audit.log"
python3 -B collect.py "$m" "$log" "$m.names" BatchBase.lean "Audit$m.lean" "saved/$m-audit.log" deps/toolchain.txt
