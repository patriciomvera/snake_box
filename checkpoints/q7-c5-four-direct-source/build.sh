#!/usr/bin/env bash
# Complete source-only build; no contributor .olean files or solver.
# Run stock Lean phases first, then physical/final under the pinned warm
# Mathlib 4.33.1 environment (e.g. lake env bash build.sh ... physical).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "${1:?new build output directory}")
PHASE=${2:-all}; JOBS=${JOBS:-1}; TIMEOUT=${TIMEOUT:-1800}
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
(cd "$HERE"; sha256sum --quiet -c SHA256SUMS)
mkdir -p "$OUT"/{objects,logs,receipts}
export HERE OUT TIMEOUT
export LEAN_PATH="$OUT/objects${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=1
build_one() {
  local name=$1 src="$HERE/$1.lean" obj="$OUT/objects/$1.olean"
  local receipt="$OUT/receipts/$1.sha256" log="$OUT/logs/$1.log"
  # Reuse only results from this isolated build, with exact source/object/log
  # identities. Never supply prebuilt contributor objects.
  if [[ -f $receipt ]] && sha256sum --quiet -c "$receipt";then
    printf 'verified local checkpoint: %s\n' "$name"; return
  fi
  local tmp="$obj.tmp.olean"
  rm -f "$receipt" "$tmp"
  printf 'kernel compile: %s\n' "$name"
  if ! /usr/bin/time -v timeout "$TIMEOUT" lean -j1 -s65536 -o "$tmp" "$src" > "$log" 2>&1;then return 1;fi
  test -s "$tmp" || return 1
  mv "$tmp" "$obj" || return 1
  sha256sum "$src" "$obj" "$log" > "$receipt"
}
export -f build_one
phase() {
  local mode=$1 prereq
  case "$mode" in
    data) prereq="engine";;
    assembly) prereq="engine data";;
    physical) prereq="engine";;
    final) prereq="engine data assembly physical";;
    *) prereq="";;
  esac
  for pm in $prereq;do while read -r mod; do sha256sum --quiet -c "$OUT/receipts/$mod.sha256" || return 1;done < "$HERE/BUILD-$pm.txt";done
  if [[ $mode == data ]] && [[ "$JOBS" -gt 1 ]];then
    # The data modules are independent and import only the stock Lean engine.
    # Use JOBS>1 only with separate measured RAM/CPU headroom.
    xargs -r -n1 -P "$JOBS" bash -c 'build_one "$1"' _ < "$HERE/BUILD-data.txt"
  else
    while read -r mod; do build_one "$mod"; done < "$HERE/BUILD-$mode.txt"
  fi
}
case "$PHASE" in
  all) for mode in engine data assembly physical final; do phase "$mode"; done ;;
  engine|data|assembly|physical|final) phase "$PHASE" ;;
  *) echo "Unknown phase: $PHASE" >&2;exit 2 ;;
esac
if [[ $PHASE == all || $PHASE == final ]];then
  # Exact final theorem audit, independently of module/receipt counts.
  grep -F "'FourShared5.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]" "$OUT/logs/FourShared5.log"
  for n in P127Exact20 P1221Exact24 P1231Exact20 P1231Exact36;do
    grep -F "'$n.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]" "$OUT/logs/${n}Final.log"
  done
  echo 'All four direct donor proofs and combined pure assertion were kernel checked.'
fi
