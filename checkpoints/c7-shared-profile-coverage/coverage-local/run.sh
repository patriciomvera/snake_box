#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS --quiet
lean=${LEAN_BIN:-lean}; "$lean" --version | grep -F 'version 4.33.1'
mkdir -p build logs
export LEAN_PATH="$PWD/build"
compile() {
 local n="$1" f="$1.lean" h
 h=$(sha256sum "$f"|cut -d' ' -f1)
 if [[ -s build/$n.olean && -s logs/$n.ok ]] &&
    [[ $(head -1 logs/$n.ok) = "$h" ]] &&
    tail -1 logs/$n.ok | sha256sum -c --quiet -; then return; fi
 "$lean" -M"${LEAN_MAX_MB:-2400}" -j1 -s65536 -o "build/$n.olean" "$f" > "logs/$n.log" 2>&1 || { tail -100 "logs/$n.log"; exit 1; }
 if grep -E '(^| )error:|sorryAx' "logs/$n.log"; then exit 2; fi
 printf '%s\n' "$h" > "logs/$n.ok"; sha256sum "build/$n.olean" >> "logs/$n.ok"
}
compile C7FastCore
compile RowUnit58-direct
for i in $(seq -w 0 58); do compile "RowUnit$i"; done
compile RowsJoined
compile H3FastJoined
grep -F "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/H3FastJoined.log ||
grep -F "'OMA.solution' depends on axioms: [propext, Quot.sound]" logs/H3FastJoined.log
