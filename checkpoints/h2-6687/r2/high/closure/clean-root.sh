#!/bin/bash
set -euo pipefail
p=$(realpath "$1")
d=$(mktemp -d)
cd "$d"
unzip -q "$p" -d package
unset LEAN_PATH LEAN_SRC_PATH MATH_ROOT
cd package
bash replay.sh /workspace/BoardMath.tar.zst
