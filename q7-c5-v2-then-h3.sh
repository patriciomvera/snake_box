#!/usr/bin/env bash
set -uo pipefail
bash q7-c5-header-v2.sh
rc=$?
echo "C5 HEADER V2 PROCESS EXIT $rc; no simultaneous Lean; next H3 repair"
bash q7-c7-h3-repair.sh
