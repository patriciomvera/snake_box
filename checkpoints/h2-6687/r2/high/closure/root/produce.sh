#!/bin/bash
# Export the legacy root implications and the C2-C4 result separately.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
L=${L:-$(realpath ../../../..)}
I=$(realpath "$L/..")
W=$(realpath "$I/..")
N=${N:-$(realpath ..)}
export MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1 LEAN_SYSROOT=$(lean --print-prefix)
umask 077
ulimit -s 65536
lean --version |grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
python3 -B gen.py --lts "$L"
(cd "$L"; sha256sum --quiet -c "$here/inputs.sha256")
case "$1" in
 Parent)
  (cd "$I"; sha256sum --quiet -c "$here/parent-objects.sha256")
  export LEAN_PATH="$L/verified:$I/shared-counts/diagnostic:$L/local-base/bobjs:$I/shared-counts/private-defs:$I/continue-863/pair-restore/objects"
  limit=600
  ;;
 Lower)
  : "${BANK:?use dedicated persistent disk or empty scratch with 7.2 GB free (9.4 GB for PARK106=0)}"
  BANK=$(realpath "$BANK")
  s=$L/units/native/objects
  (cd "$L"; sha256sum --quiet -c units/restore/accepted.sha256)
  mkdir -p "$BANK"/{low,four,root}
  # C4 has an unrelated module named Bridge. Scope this path to Root only.
  if [[ ! -e "$BANK/root/Root.olean" ]]; then ln -s "$L/verified/Root.olean" "$BANK/root/"; fi
  cmp "$BANK/root/Root.olean" "$L/verified/Root.olean"
  python3 -B "$L/units/native/restore_low.py" "$W" "$BANK" "$s"
  if [[ ${PARK106:-1} == 1 ]]; then
    (cd "$I"; sha256sum --quiet -c "$here/lower-inputs.sha256")
    python3 -B restore-selected.py "$W" "$BANK" "$s"
  else
    python3 -B "$L/units/native/restore_four.py" "$W" "$BANK" "$s"
  fi
  export LEAN_PATH="$L/units/diag:$BANK/root:$I/shared-counts/diagnostic:$L/local-base/bobjs:$I/shared-counts/private-defs:$BANK/low:$s:$BANK/four"
  limit=5400
  ;;
 *) exit 2;;
esac
m=Api$1
test ! -e "$m.olean"
test ! -e "$m.log"
export READER_ROOT=$N
reader=("$N/read-public" "$m.lean" "$here/$m.olean")
if [[ $1 == Lower && ${PARK106:-1} == 1 ]];then
  reader=(python3 -B -u stream-lower.py "$I" "$BANK")
fi
printf 'end\n' | python3 "$I/shared-counts/guard.py" "$limit" "${reader[@]}" 2>&1 | tee "$m.log"
grep -Fx COMPLETE "$m.log"
grep -Fx 'OMA guard: ok' "$m.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = 2
if grep -E 'sorryAx|uses .sorry.|error:' "$m.log";then exit 1;fi
sha256sum "$m.lean" "$m".olean* "$m".ir* "$m.log" > "$m.sha256"
