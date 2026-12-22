#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'Lean (version 4.33.1,'
if [[ -n "${1:-}" ]]; then
  diff -u <(sed -n '/^def H2 : Prop :=/,/^     c 0 = 2)/p' "$1") \
          <(sed -n '/^def H2 : Prop :=/,/^     c 0 = 2)/p' Q6TwoAxis.lean)
fi
actual=$(lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Q6TwoAxis.lean) || { echo "$actual"; exit 1; }
echo "$actual"
diff -u Q6TwoAxis.log <(echo "$actual")
