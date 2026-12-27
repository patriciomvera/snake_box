#!/bin/bash
# Full stock consumer from a matching external Mathlib archive.
set -euo pipefail
archive=$(realpath "${1:?pass /absolute/BoardMath.tar.zst}")
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
want=645982c45fcaf661bd6d1c09786af621ffc3e8b37b14c4a91f94175bc0fe29c6
test "$(sha256sum "$archive" | cut -d' ' -f1)" = "$want"
d=$(mktemp -d)
echo "Mathlib staging directory $d"
awk '{print "bobjs/"$2}' lower/mathlib.sha256 | tar -C "$d" --zstd -xf "$archive" -T -
unset LEAN_PATH LEAN_SRC_PATH
export MATH_ROOT=$d/bobjs
bash verify.sh
