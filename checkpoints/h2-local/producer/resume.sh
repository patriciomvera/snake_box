#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
export TOP="$PWD" L="$PWD/lts-counts" D="$PWD/lts-counts/units/highmod" B="$PWD/lts-counts/units/highmod/nativeNext"
: "${Q7_PRIVATE_ROOT:?set to an absolute directory containing higher/ and BoardMath.tar.zst}"
test "${Q7_PRIVATE_ROOT:0:1}" = /
test "$(getconf PAGESIZE)" = 4096
test "$(uname -m)" = x86_64
test -f /sys/fs/cgroup/memory.stat
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT OTHER_JOB RESULT PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$TOP/scratch" W="$Q7_PRIVATE_ROOT"
[[ "$TMPDIR" != *[[:space:]]* ]]
sha256sum --quiet -c SHA256SUMS
ulimit -s 65536
sys="$(lean --print-prefix)"
(cd "$sys"; sha256sum --quiet -c "$TOP/TOOLS.sha256")
export Q7_LEANTAR="$sys/bin/leantar"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
case "${1:?prepare, six, seven or a batch}" in
  prepare)
    mkdir "$TMPDIR" "$L/local-base"
    (cd "$Q7_PRIVATE_ROOT"; head -1 "$TOP/EXTERNAL.sha256" | sha256sum --quiet -c -)
    awk '$2 ~ /^lts-counts\/local-base\/bobjs\// {sub("^lts-counts/local-base/","",$2);print $2}' "$B/deps/extra.sha256" |
        tar -C "$L/local-base" --zstd -xf "$Q7_PRIVATE_ROOT/BoardMath.tar.zst" --files-from=-
    sha256sum --quiet -c "$B/deps/extra.sha256"
    cd "$B"
    python3 -B deps/deps.py --top "$TOP" --base "$Q7_PRIVATE_ROOT/higher/Higher-base.zip" --sysroot "$sys" --only-listed
    python3 -B closure.py --index higher.tsv --from-graph
    gcc -fPIC -shared -O3 -o storage3.so storage.c -I"$sys/include" -lzstd -lcrypto -pthread
    bash build-reader.sh
    exit 0;;
esac
cd "$B"
test -d "$TMPDIR" && test -s storage3.so && test -x read-public || exit 1
(cd "$TOP"; sha256sum --quiet -c "$B/deps/extra.sha256")
tag="replay-$1-$(date +%s)-$$"
case "$1" in
  assemble)
    pkg=$(realpath "${2:?audit package directory}")
    (cd "$pkg";sha256sum -c --quiet SHA256SUMS)
    w=$(mktemp -d)
    python3 -B "$pkg/makeAssembly.py" "$w" "$pkg/source"
    for m in BatchBase BatchA BatchB1 BatchB2 BatchC BatchD BatchE1 BatchE2 BatchF1 BatchF2 BatchG BatchJoin BatchY1 BatchY2 BatchY3 BatchY4 BatchYJoin ApiSix;do
       cp "$m".olean* "$m".ir* "$w/"
    done
    cp JoinedFiveSplit.lean "$w/ApiFive.lean"
    cp JoinedSeven.lean "$w/ApiSeven.lean"
    cd "$w"
    bash "$pkg/stock.sh" Spec Minimum Five Six Seven Repeated Distinct Residual ApiFive ApiSeven AuditFive AuditSix AuditSeven HighClosed AuditUpper
    grep -F "'upperMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]" AuditUpper.log
    echo "$w";;
  six)   test ! -e ApiSix.olean; bash attempt.sh six "$tag";;
  seven) test ! -e ApiSeven.olean; bash single.sh seven "$tag";;
  B[12]|E[12]|F[12]) export LEAN_PATH="$PWD"; bash slice.sh "$1" "$tag"; bash batch-check.sh "$1" "$tag";;
  A|C|D|G|Y[1-4]) export LEAN_PATH="$PWD"; bash batch.sh "$1" "$tag"; bash batch-check.sh "$1" "$tag";;
  Join|YJoin) export LEAN_PATH="$PWD"; bash batch.sh "$1" "$tag";;
  *) echo 'Unknown target' >&2; exit 2;;
esac
