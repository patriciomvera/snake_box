set -euo pipefail
cg="/sys/fs/cgroup$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)"
test "$(cat "$cg/memory.max")" = 12884901888
test "$(cat "$cg/memory.swap.max")" = 0
echo "Scope limit $(cat "$cg/memory.max")"
report() {
  echo "Scope peak $(cat "$cg/memory.peak")"
  cat "$cg/memory.events"
}
trap report EXIT
/usr/bin/time -v bash check-leaves.sh check "$WORK"
