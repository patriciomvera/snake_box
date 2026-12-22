#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
cp ForkEvidence.lean Triple.lean Axis.lean "$out"
cd "$out"
export LEAN_PATH="$out"
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ForkEvidence.olean ForkEvidence.lean
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false Triple.lean
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false Axis.lean
