#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
N=${N:-$(realpath ..)}
I=$(realpath "$L/..")
m=Api$1
: "${BANK:?temporary unpack directory required}"
export BANK MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1 LEAN_SYSROOT=$(lean --print-prefix) READER_ROOT="$N"
umask 077
ulimit -s 65536
test ! -e "$m.olean"
mkdir -p "$BANK"/{low,four,root}
s=$L/units/native/objects
(cd "$L"; sha256sum --quiet -c "$here/inputs.sha256")
case "$1" in
 Three)
   ln -s "$L/verified/Root.olean" "$BANK/root/Root.olean"
   python3 -B "$L/units/native/restore_low.py" "$W" "$BANK" "$s"
   # Heavy25Closed needs the C3 module LowClosed. A different export
   # of the same name lives in units/diag. Expose only the two adapters.
   for x in AxisAdapter ThroughThree; do
      ln -s "$L/units/diag/$x.olean" "$BANK/root/"
   done
   (cd "$BANK/low" && sha256sum LowClosed.olean Heavy25Closed.olean)
   test ! -e "$BANK/root/LowClosed.olean"
   export LEAN_PATH="$BANK/root:$I/shared-counts/diagnostic:$L/local-base/bobjs:$I/shared-counts/private-defs:$BANK/low:$s"
   reader=("$N/read-public" "$m.lean" "$here/$m.olean")
   ;;
 Four)
   (cd "$I";sha256sum --quiet -c "$here/lower-inputs.sha256")
   python3 -B restore-selected.py "$W" "$BANK" "$s"
   export LEAN_PATH="$I/shared-counts/private-defs:$BANK/four"
   reader=(python3 -B -u stream-four.py "$I" "$BANK")
   ;;
 *) exit 1;;
esac
test ! -e "$m.log"
printf 'end\n' | python3 "$I/shared-counts/guard.py" 5400 "${reader[@]}" 2>&1 | tee "$m.log"
grep -Fx COMPLETE "$m.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = 2
if grep -E 'sorryAx|uses .sorry.|error:' "$m.log";then exit 1;fi
sha256sum "$m.lean" "$m".olean* "$m".ir* "$m.log" > "$m.sha256"
