#!/usr/bin/env bash
set -uo pipefail
bash q7-c5-header-v3.sh
rc=$?
echo "C5 HEADER V3 PROCESS EXIT $rc; no simultaneous Lean; next C7 A/B"
bash q7-c7-ab-warm.sh
