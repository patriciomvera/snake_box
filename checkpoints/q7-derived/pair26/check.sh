#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
(cd .. && sha256sum --quiet -c SHA256SUMS)
out=$(mktemp -d)
python3 assemble.py "$out"
cp Spec.lean Conditions.lean Conditions.log "$out"
cd "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:-}"
for name in Spec Combined Conditions; do
  lean -s65536 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" | tee "$name.audit"
  if grep -Eq 'sorryAx|error:' "$name.audit"; then exit 1; fi
done
cmp Conditions.audit Conditions.log
echo "Local audit completed in $out"
