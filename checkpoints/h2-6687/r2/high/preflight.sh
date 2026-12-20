#!/bin/bash
# Run only on a private preview with the proposed reductions already staged.
set -euo pipefail
here=$(cd "$(dirname "$0")";pwd)
cd "${1:?pass the absolute path of the staged open-math-agents checkout}"
src=$PWD
sha256sum -c --quiet "$here/checker.sha256"
out=$(mktemp -d)
echo "Staging directory $out"
mkdir -p "$out/OMAReductions" "$out/OMAStatements"
base=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2
cmp "reductions/$base.lean" "$here/reductions/$base.lean"
for input in "$here"/reductions/"$base".H2.R1*.lean "$here"/proofs/"$base".H2.R1*.lean; do
  f=${input#"$here/"}
  cmp "$f" "$input"
  result="$out/$(basename "$f" .lean).json"
  OMA_LINT_MERGED=1 bash tools/check.sh "$f" "$result" --batch-lint-only
  mod=$(python3 -c 'import json,sys;d=json.load(open(sys.argv[1]));assert d["ok"];print(d["imports"])' "$result")
  echo "$f lint ok"
  if [[ $f = proofs/* ]]; then
    (cd "$out"; lean --run "$src/tools/oma_stage.lean" "$src" "$mod")
    python3 -I tools/lint.py --merged "$out" "$mod" >"$out/$mod.json"
    echo "$mod staged, merged ancestors lint ok"
  fi
done
