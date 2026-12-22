#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'Lean (version 4.33.1,'
if [[ -n "${1:-}" ]]; then
  diff -u <(sed -n '/^def H2 : Prop :=/,/^     c 0 = 2)/p' "$1") \
          <(sed -n '/^def H2 : Prop :=/,/^     c 0 = 2)/p' Q6TwoAxis.lean)
fi
work=$(mktemp -d)
export LEAN_PATH="$work:${LEAN_PATH:-}"
for m in Q6TwoAxis Common Saturation; do
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$work/$m.olean" "$m.lean" | tee "$work/$m.log"
  cmp "$m.log" "$work/$m.log"
  if grep -Eq 'sorryAx|error:' "$work/$m.log"; then exit 1; fi
done
