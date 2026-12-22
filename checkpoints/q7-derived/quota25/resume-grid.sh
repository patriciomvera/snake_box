#!/usr/bin/env bash
# Run in an isolated writable directory per chart, with the verified prefix on LEAN_PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?Include the compiled quota25 prefix and pinned Mathlib}"
case "${1:-}" in
  1|22|8201|268435465) generator=odd.py; width=240 ;;
  134217750) generator=periodic.py; width=1 ;;
  268443657) generator=periodic.py; width=2 ;;
  *) echo 'Expected a pending chart ID' >&2; exit 2 ;;
esac
n=$1
out=${2:?Supply a separate persistent output directory}
mkdir -p "$out"
cd "$out"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
tools=(layer-input.txt chart25.py adapt.py grid.py compress25.py periodic.py odd.py oddgrid.py combine.py)
if [[ ! -e generated.sha256 ]]; then
  [[ -z $(ls -A) ]] || { echo 'Choose an empty directory for initial generation' >&2; exit 1; }
  for t in "${tools[@]}"; do cp "$src/$t" .; done
  python3 chart25.py "$n"
  python3 "$generator" "$n" "$width"
  python3 combine.py "$n"
  echo "$n" > chart.id
  sha256sum chart.id *.lean *.py layer-input.txt >generated.sha256
fi
sha256sum --quiet -c generated.sha256
test "$(cat chart.id)" = "$n"
for t in "${tools[@]}"; do cmp "$src/$t" "$t"; done
if [[ ${3:-} == --prepare-only ]]; then exit 0; fi
for f in "Input$n.lean" "G${n}_Start.lean" C${n}_*.lean "Check$n.lean" G${n}_K*.lean "G${n}_End.lean"; do
  m=${f%.lean}
  if [[ -s "$m.seal" ]]; then sha256sum --quiet -c "$m.seal"; continue; fi
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$f" >"$m.log" 2>&1 || { tail -10 "$m.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error[:(]' "$m.log"; then exit 1; fi
  if [[ "$f" == "G${n}_End.lean" ]]; then
    grep -Fx "'Q6TwoAxis.Mid25.D$n.route$n' depends on axioms: [propext, Classical.choice, Quot.sound]" "$m.log"
  fi
  sha256sum "$f" "$m.log" "$m.olean" generated.sha256 > "$m.seal.tmp"
  mv "$m.seal.tmp" "$m.seal"
done
