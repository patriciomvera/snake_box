#!/bin/bash
# Run from the fork directory in the public q7-derived checkpoint.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
build=$(mktemp -d)
cp ../Definitions.lean ForkEvidence.lean Redirect.lean "$build/"
(
  cd "$build"
  export LEAN_PATH="$build" LEAN_NUM_THREADS=1
  for m in Definitions ForkEvidence Redirect; do
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" | tee "$m.log"
  done
)
cmp Redirect.log "$build/Redirect.log"
if grep -Eq 'sorryAx|uses .sorry.|error:' "$build/"*.log; then exit 1; fi
