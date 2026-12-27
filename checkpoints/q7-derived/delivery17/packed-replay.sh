#!/bin/bash
set -euo pipefail
lean --version | grep 819816b2
sha256sum -c SHA256SUMS
: "${LEAN_PATH:?Supply the archived higher crossing library with VFit VClauses VPorts VPhase and their prerequisites}"
export LEAN_PATH="$PWD:$LEAN_PATH"
ulimit -s 65536
for i in Replay Store Interface Seeds Over Defs Segment0 Segment4 Segment8 Segment12 Segment16 Segment20 Segment24 Segment28 Segment32 Segment36 Segment40 Segment44 Segment48 Segment52 Segment56 Segment60 Combined Pin Joined;do
 lean -j1 -s65536 -o "$i.olean" "$i.lean"
done
