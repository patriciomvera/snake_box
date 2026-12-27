#!/usr/bin/env bash
set -euo pipefail
cg="/sys/fs/cgroup$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)"
test "$(cat "$cg/memory.max")" = 12884901888
test "$(cat "$cg/memory.swap.max")" = 0
test -f "$Q7_GATE"
cd "$WORK/FC"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -z "$(git status --porcelain)"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
(while sleep 45; do echo "Scope sample $(cat "$cg/memory.current") $(cat "$cg/memory.peak")"; done) & monitor=$!
report() { kill "$monitor" || true; echo "Scope peak $(cat "$cg/memory.peak")"; cat "$cg/memory.events"; }
trap report EXIT
echo "BEGIN $(basename "$Q7_GATE") $(date -u)"
/usr/bin/time -v lake env lean -M9000 -j1 -s65536 "$Q7_GATE"
