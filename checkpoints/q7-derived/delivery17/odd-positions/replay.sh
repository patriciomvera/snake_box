#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
python3 verify.py "$1"
cd ../local-joins
sha256sum --quiet -c SHA256SUMS
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
python3 archive.py odd "$2" ../odd-positions/Gaps93.lean | sed '1d' | diff -u ../odd-positions/Gaps93.audit -
