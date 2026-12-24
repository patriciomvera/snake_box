#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
lean --version | grep -F 819816b2
ulimit -s 65536
: "${LEAN_PATH:?Use absolute paths for matching private higher libraries and the Transfer and Z geometry imports}"
build() { for m; do lean -j1 -s65536 -o "$m.olean" "$m.lean"; done; }
case "$1" in
 V) cd v; export LEAN_PATH="$PWD:$LEAN_PATH"
    build Replay Store Interface Seeds Over Defs Pin Compact Equivalence Stage
    for i in {0..60..4}; do build "Segment$i"; done
    build Combined Joined Balanced ;;
 C4|U) cd u; export LEAN_PATH="$PWD:$LEAN_PATH"
    build Replay Store Interface Over Compact
    if [[ "$1" = C4 ]]; then build Four123457 Four033556 Four125566 Ten
    else build BindU60a21 Boundary Trial0 Trial1 JoinTwo; fi ;;
 *) exit 2;;
esac
