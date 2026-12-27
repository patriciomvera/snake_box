#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F '4.33.1'
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false ForkEvidence.lean
