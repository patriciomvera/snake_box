#!/usr/bin/env bash
set -euo pipefail
export D=$(realpath "$1") OUT=$(realpath "$2")
base=$(realpath "$3")
target=${4:-33}
source "$OUT/restore40.sh" "$D" "$OUT" "$base"
if [ "${MATCH_LOCAL:-0}" = 1 ];then
 python3 "$OUT/share.py" use
 (cd base;sha256sum --quiet -c BASE.sha256)
fi
python3 -u "$OUT/memimport.py" "$target"
