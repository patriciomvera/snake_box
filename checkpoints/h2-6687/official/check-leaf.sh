#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OMA:?clean open-math-agents checkout}" "${OMA_FC:?pinned FormalConjectures checkout}"
export OMA_FC
case "${1:-}" in 1|2|3) ;; *) exit 2;; esac
: "${2:?complete Lean exclusion body}" "${3:?new absolute verdict path}"
[[ $3 == /* && ! -e $3 ]]
test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
while read -r h f;do test "$(git hash-object "$OMA/$f")" = "$h";done < blobs.txt
while read -r h f;do test "$(git hash-object "$OMA/$f")" = "$h";done < checker-blobs.txt
out="$OMA/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R1.H$1.lean"
set -C
{
 cat FinitePrefix.lean
 echo
 cat "$2"
 echo
 echo "theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1.H$1 :="
 case "$1" in
 1) echo '  (WordPrefix.all_three excludeWords).1';;
 2) echo '  (WordPrefix.all_three excludeWords).2.1';;
 3) echo '  (WordPrefix.all_three excludeWords).2.2';;
 esac
} > "$out"
(cd "$OMA" && bash tools/check.sh "proofs/${out##*/}" "$3")
