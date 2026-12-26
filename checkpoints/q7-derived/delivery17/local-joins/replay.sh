#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
lean --version |grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
build=$(mktemp -d /dev/shm/q7join.XXXXXX)
export LEAN_PATH="$build:$LEAN_PATH"
case "$1" in
 odd)
  python3 archive.py odd "$2" Odd86.lean >"$build/Odd86.log"
  ;;
 six)
  for k in SixCheck26 Link87 Reuse89;do
    lean -j1 -s65536 -o "$build/$k.olean" "$k.lean" >"$build/$k.log"
  done
  python3 archive.py six "$2" Six90.lean >"$build/Six90.log"
  ;;
 *) exit 2;;
esac
python3 guard.py "$1" "$build"
