#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" = 2
case "$1" in
 higher) file=HigherJoint.lean; thm=checked_five_to_seven;;
 local) file=LocalBound.lean; thm=OMA.solution;;
 *) exit 2;;
esac
: "${LEAN_PATH:?supply absolute paths to the verified modules}"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
sha256sum --quiet -c SHA256SUMS
test ! -e "$2"
ulimit -s 65536
lean -j1 -s65536 "$file" 2>&1 | tee "$2"
grep -F "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$2"
if grep -Eq 'sorryAx|uses .sorry.|error:' "$2"; then exit 1; fi
sha256sum "$file" "$2"
