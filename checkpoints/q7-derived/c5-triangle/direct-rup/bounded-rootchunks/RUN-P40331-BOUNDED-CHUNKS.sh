#!/usr/bin/env bash
# Stock Lean source-only full proof; independent B ranges may run on isolated workers.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'version 4.33.1'
mkdir -p build logs
export LEAN_PATH="$PWD/build"
M=${LEAN_MAX_MB:-2400}
compile(){
 local f=$1 n h rc=0
 n=$(basename "$f" .lean); h=$(sha256sum "$f"|cut -d' ' -f1)
 if [[ -s build/$n.olean && -s logs/$n.ok ]] && [[ $(head -1 "logs/$n.ok") == "$h" ]] && tail -1 "logs/$n.ok" |sha256sum -c - >/dev/null; then return; fi
 echo "CHECK $n $h"
 time lean -M"$M" -j1 -s65536 -o "build/$n.olean" "$f" >"logs/$n.log" 2>&1 || rc=$?
 if [[ $rc != 0 ]]; then tail -c 4000 "logs/$n.log"; return "$rc"; fi
 printf '%s\n' "$h" > "logs/$n.ok.tmp"; sha256sum "build/$n.olean" >>"logs/$n.ok.tmp"; mv "logs/$n.ok.tmp" "logs/$n.ok"
}
# Each independent B worker requires only the reusable core. Transfer neither raw
# traces nor private banks; proof source and exact receipt manifest suffice.
compile core/RupReplay5.lean
if [[ ${1:-} == b-range ]]; then
 for i in $(seq "$2" "$3"); do printf -v n 'P40331B%05d' "$i"; compile "proof/$n.lean"; done
 exit
fi
for f in TriangleModel5.lean TriangleMustExit5.lean; do compile "core/$f"; done
for f in proof/P40331Links*.lean; do compile "$f"; done
compile proof/P40331Roots.lean
compile proof/P40331RootChunks.lean
compile proof/P40331ChunkValidity.lean
for f in proof/P40331B*.lean; do compile "$f"; done
for f in proof/P40331A*.lean; do compile "$f"; done
compile proof/P40331Refutation.lean
compile proof/P40331Group.lean
cat logs/P40331Group.log
