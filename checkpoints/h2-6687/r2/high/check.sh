#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
work=$(mktemp -d)
echo "Isolated artifacts in $work"
python3 replay.py "$work"
cd "$work"
unset LEAN_SRC_PATH
export LEAN_PATH="$work" LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
for m in Spec Minimum Five Six Seven Repeated Distinct MonoFive MonoSix MonoRepeated MonoDistinct Residual; do
  echo "Checking $m"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" 2>&1 |tee "$m.log"
  python3 - "$m" <<'PY'
from pathlib import Path
import re,sys
n=sys.argv[1]
s=Path(n+'.log').read_text()
assert not re.search(r'sorryAx|uses .sorry.|error[:(]',s),n
expected={'Spec':0,'Residual':5}.get(n,1)
assert s.splitlines().count('OMA guard: ok')==expected,n
reports=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.M)
assert len(reports)==expected,n
for name,items in reports:
    assert set(items.replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},name
PY
done
