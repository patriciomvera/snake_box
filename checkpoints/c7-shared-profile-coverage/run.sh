#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
oma="$(realpath "$1")"
fc="$(realpath "$2")"
shift 2
test "$(git -C "$oma" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
(cd "$here" && sha256sum -c SHA256SUMS --quiet)
(cd "$oma" && sha256sum -c "$here/checker.sha256" --quiet)
test "$(git -C "$fc" rev-parse HEAD)" = "$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$oma/data/catalog.json")"
mkdir -p "$oma/reductions" "$oma/proofs" "$oma/c7-profile-verdicts"
for f in "$here"/ancestors/*.lean "$here"/reductions/*.lean; do
  dest="$oma/reductions/$(basename "$f")"
  if [ -e "$dest" ]; then cmp "$f" "$dest"; else cp "$f" "$dest"; fi
done
for f in "$here"/proofs/*.lean; do
  dest="$oma/proofs/$(basename "$f")"
  if [ -e "$dest" ]; then cmp "$f" "$dest"; else cp "$f" "$dest"; fi
done
cd "$oma"
export OMA_FC="$fc"
root='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1'
if [[ $# -eq 0 ]]; then
  set -- "reductions/$root.lean" "proofs/$root.H3.lean" "reductions/$root.H1.R1.lean" "reductions/$root.H2.R1.lean" "reductions/$root.H2.R1.H1.R1.lean" "proofs/$root.H2.R1.H1.R1.H2.lean" "reductions/$root.H2.R1.H2.R1.lean" "proofs/$root.H2.R1.H2.R1.H2.lean"
fi
for f in "$@"; do
  [[ "$f" = reductions/*.lean || "$f" = proofs/*.lean ]]
  test -f "$here/$f"
  name=$(basename "$f" .lean)
  bash tools/check.sh "$f" "$oma/c7-profile-verdicts/$name.json" 2>&1 | tee "$oma/c7-profile-verdicts/$name.log"
  python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); assert j["verdict"]=="accepted",j; print(j["reason"])' "$oma/c7-profile-verdicts/$name.json"
done
