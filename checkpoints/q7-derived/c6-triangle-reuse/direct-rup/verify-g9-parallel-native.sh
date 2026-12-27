#!/usr/bin/env bash
# For an independently authorized, otherwise idle >=32GiB native Linux worker.
# No remote transfers or solver. Exact source-only G9 proof tree, staged true
# dependencies. Parallelize only independent modules; joins remain sequential.
set -euo pipefail
: "${LEAN:=lean}" "${JOBS:=4}" "${LEAN_MEM_MB:=4800}"
"$LEAN" --version | grep -F '4.33.1'
case "$JOBS" in 1|2|3|4) ;; *) echo 'JOBS 1..4 only'; exit 2;; esac
avail=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
# Leave >=6GiB native OS/page cache headroom; no overcommit.
test "$avail" -ge "$((JOBS * LEAN_MEM_MB * 1024 + 6291456))" || { echo 'Insufficient independent native RAM'; exit 75; }
here=$(cd "$(dirname "$0")" && pwd); cd "$here"
out="${OUT:-$here/build/G9-parallel}"; mkdir -p "$out"; out=$(cd "$out" && pwd)
d="$here/rup-final-groups/G9"; export LEAN_PATH="$out:$here:$d"
export LEAN LEAN_MEM_MB out
python3 - <<'PY'
import json,hashlib
from pathlib import Path
d=Path('rup-final-groups/G9');m=json.load(open(d/'manifest.json'))
for f,h in m['source_sha256'].items():
 with (d/f).open('rb')as s:assert hashlib.file_digest(s,'sha256').hexdigest()==h, f
print('SOURCE MANIFEST OK',len(m['source_sha256']))
PY
check_parallel() {
 set -euo pipefail
 p=$1; name=$(basename "$p" .lean); digest=$(sha256sum "$p"|cut -d ' ' -f1)
 test "$(df -Pk "$out"|tail -1|awk '{print $4}')" -ge 2097152 || { echo "Disk reserve $name"; exit 75; }
 if [ -s "$out/$name.olean" ] && [ -f "$out/receipts.log" ] && grep -Fqx "CHECKED $digest $name" "$out/receipts.log"; then return 0; fi
 printf 'START %s %s\n' "$name" "$(date -u +%FT%TZ)" >&2
 timeout 1800 "$LEAN" -j1 -M"$LEAN_MEM_MB" -s65536 -Dexponentiation.threshold=512 -o "$out/$name.olean" "$p" >"$out/$name.log" 2>&1
 if grep -E 'sorryAx|depends on axioms:.*(sorry|native_decide|unsafe)' "$out/$name.log"; then exit 3; fi
 printf 'CHECKED %s %s\n' "$digest" "$name" >> "$out/receipts.log"
 printf 'CHECKED %s\n' "$name"
}
export -f check_parallel
# Shared root semantic model, pure root chunk data and physical root theorem.
for f in ForkEvidence SixRootModel Store4Core SeedRules RupReplay5 TriangleRup; do check_parallel "$here/$f.lean"; done
check_parallel "$d/G9Config.lean"
check_parallel "$d/G9Roots.lean"
printf '%s\0' "$d"/G9RootPart*.lean | xargs -0 -n1 -P"$JOBS" bash -c 'check_parallel "$1"' _
check_parallel "$d/G9RootProof.lean"
# All exact D data modules first. B kernel and A exact mappings depend only
# on D/roots, NOT on prior B or A; so each stage truly parallelizes.
printf '%s\0' "$d"/G9D[0-9]*.lean | xargs -0 -n1 -P"$JOBS" bash -c 'check_parallel "$1"' _
printf '%s\0' "$d"/G9B[0-9]*.lean | xargs -0 -n1 -P"$JOBS" bash -c 'check_parallel "$1"' _
printf '%s\0' "$d"/G9A[0-9]*.lean | xargs -0 -n1 -P"$JOBS" bash -c 'check_parallel "$1"' _
for f in "$d"/G9J[0-9]*.lean; do check_parallel "$f"; done
check_parallel "$d/G9Done.lean"
grep -F "'Q7Direct.G9.done' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/G9Done.log"
printf 'GROUP_KERNEL_ACCEPTED G9 %s\n' "$(sha256sum "$d/G9Done.lean"|cut -d ' ' -f1)"
