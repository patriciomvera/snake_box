#!/usr/bin/env bash
# Run in a fresh unpacked source package, using pinned Lean 4.33.1. No private
# imports, path search, or trust in previous .olean files. Every source SHA is
# checked first. Compile group blocks once, reusing only this run's outputs.
set -euo pipefail
g=${1:?group G7 G9 G11 G25 G33}
: "${LEAN:=lean}"
"$LEAN" --version | grep -F '4.33.1'
case "$g" in G7|G9|G11|G25|G33) ;; *) exit 2;; esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
out="${OUT:-$here/build/$g}"
mkdir -p "$out"; out=$(cd "$out" && pwd)
export LEAN_PATH="$out:$here:$here/rup-final-groups/$g"
python3 - "$g" <<'PY'
from pathlib import Path
import sys,json,hashlib
d=Path('rup-final-groups')/sys.argv[1];m=json.load(open(d/'manifest.json'))
for f,h in m['source_sha256'].items():
 with (d/f).open('rb')as s:assert hashlib.file_digest(s,'sha256').hexdigest()==h, f
print('SOURCE MANIFEST OK',sys.argv[1],len(m['source_sha256']))
PY
check() {
 local p=$1 name
 name=$(basename "$p" .lean)
 # Do not reuse unexpected artifacts from outside this fresh output root.
 local log="$out/$name.log"
 local minavail=4194304 memcap="${LEAN_MEM_MB:-2400}"
 if [[ "$name" =~ ^G9RootPart[0-9]+$ ]]; then minavail=3670016; memcap=1800; fi
 # Measured B packets >1000 direct RUP hints hit M2400 (B2/B3) and
 # exact M4800 retry passed. Start this class only with >=6.2GiB actual RAM,
 # avoiding a predictable failing attempt. Other modules retain M2400.
 if [[ "$name" =~ ^G9B[0-9]{5}$ ]]; then
   idx=${name#G9B}
   hints=$(python3 -c 'import sys,json;print(json.load(open(sys.argv[1]))["blocks"][int(sys.argv[2])]["hints"])' "$here/rup-final-groups/$g/manifest.json" "$idx")
   if [ "$hints" -gt 1000 ]; then minavail=6501172; memcap=4800; fi
 fi
 test "$(df -Pk "$out" | tail -1 | awk '{print $4}')" -ge 1782580 || { echo "Disk reserve too low: $name"; exit 75; }
 local digest; digest=$(sha256sum "$p"|cut -d ' ' -f1)
 # Resume only this pinned source-built output directory from this run's exact
 # receipts, never imported historical binary banks.
 if [ -f "$out/$name.olean" ] && [ -f "$out/receipts.log" ] && grep -Fqx "CHECKED $digest $name" "$out/receipts.log"; then return 0; fi
 # One module at a time; wait for enough RAM only while holding the common
 # semaphore. Release after every module, so other branches continue.
 exec 9>/tmp/q7-lean-verify.lock
 while :; do
   flock 9
   if [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge "$minavail" ]; then break; fi
   flock -u 9
   sleep 5
 done
 printf '%s %s\n' "$(date -u +%FT%TZ)" "$name" | tee -a "$out/sequence.log"
 run_lean() {
   local cap=$1
   if command -v /usr/bin/time >/dev/null 2>&1; then
     timeout 600 /usr/bin/time -f 'elapsed=%e maxrss_kib=%M exit=%x' "$LEAN" -j1 -M"$cap" -s65536 -Dexponentiation.threshold=512 -o "$out/$name.olean" "$p" >"$log" 2>&1
   else
     timeout 600 "$LEAN" -j1 -M"$cap" -s65536 -Dexponentiation.threshold=512 -o "$out/$name.olean" "$p" >"$log" 2>&1
   fi
 }
 rc=0
 run_lean "$memcap" || rc=$?
 if [ "$rc" -ne 0 ]; then
   # One exact adaptive retry only for a real memory-limit failure, not syntax,
   # timeout, statement mismatch, or prior acceptance. Release lock while waiting.
   if [ "$memcap" = 2400 ] && { [ "$rc" = 137 ] || grep -Ei 'excessive memory|out of memory|memory limit' "$log"; }; then
     cp "$log" "$out/$name.M2400-failure.log"
     flock -u 9
     while :; do
       flock 9
       test "$(df -Pk "$out" | tail -1 | awk '{print $4}')" -ge 1782580 || { echo "Disk reserve during adaptive retry: $name"; exit 75; }
       if [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge 6501172 ]; then break; fi
       flock -u 9; sleep 10
     done
     echo "RETRY_EXACT_MODULE_M4800 $name" | tee -a "$out/sequence.log"
     run_lean 4800
   else
     echo "EXACT_MODULE_FAILURE $name exit=$rc" >&2
     exit "$rc"
   fi
 fi
 if grep -E 'sorryAx|depends on axioms:.*(sorry|native_decide|unsafe)' "$log"; then exit 3; fi
 printf 'CHECKED %s %s\n' "$digest" "$name" | tee -a "$out/receipts.log"
 flock -u 9
 exec 9>&-
 sleep 1
}
for f in ForkEvidence SixRootModel Store4Core SeedRules RupReplay5 TriangleRup; do check "$here/$f.lean"; done
d="$here/rup-final-groups/$g"
check "$d/${g}Config.lean"
check "$d/${g}Roots.lean"
for f in "$d"/"${g}RootPart"*.lean; do check "$f"; done
check "$d/${g}RootProof.lean"
if [ "${G9_ROOT_ONLY:-1}" = 1 ]; then
  echo "G9_TYPED_ROOTS_KERNEL_READY (group not yet accepted; heavier stages held for C4 disk priority)"
  exit 0
fi
# True topological per-block execution; prior D/B/A and join receipts reused.
mapfile -t datafiles < <(printf '%s\n' "$d"/"${g}D"[0-9]*.lean)
for ((k=0;k<${#datafiles[@]};k++)); do
 id=$(printf '%05d' "$k")
 check "$d/${g}D${id}.lean"
 check "$d/${g}B${id}.lean"
 check "$d/${g}A${id}.lean"
 if (( k % 16 == 15 || k+1 == ${#datafiles[@]} )); then
   j=$(printf '%04d' "$((k/16))")
   check "$d/${g}J${j}.lean"
 fi
done
check "$d/${g}Done.lean"
grep -F "'Q7Direct.$g.done' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/${g}Done.log"
printf 'GROUP_KERNEL_ACCEPTED %s %s\n' "$g" "$(sha256sum "$d/${g}Done.lean"|cut -d ' ' -f1)"
