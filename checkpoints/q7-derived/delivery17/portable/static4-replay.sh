#!/usr/bin/env bash
set -euo pipefail
umask 077
test "$(lean --version | grep -c '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6')" = 1
cd "$1"
export LEAN_PATH="$PWD"
sha256sum -c --quiet STATIC.sha256
while read -r digest src; do
  m=${src%.lean}
  if [[ -z ${dirty:-} && -s $m.olean && -f $m.ok && $(cat "$m.ok") == "$digest" ]]; then continue; fi
  dirty=1
  echo "$src $(date -u +%FT%T)"
  lean -j1 -s65536 -DmaxRecDepth=8192 -DmaxHeartbeats=12000000 -Dexponentiation.threshold=512 -o "$m.olean" "$src" > "$m.log" 2>&1 || { head -c 1100 "$m.log"; exit 2; }
  if grep -E 'sorry|error:|failed to compile' "$m.log"; then exit 3; fi
  printf '%s\n' "$digest" > "$m.ok"
done < STATIC.sha256
python3 - <<'PY'
import re,glob
from pathlib import Path
log,=glob.glob("Discharge*.log")
report=Path(log).read_text()
code=Path(log).stem[len('Discharge'):]
for decl in ('bridge'+code,'discharge'+code):
    match=re.search(re.escape("'"+decl+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
    if not match or set(re.split(r',\s*',match[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit("unexpected audit: "+decl)
print(report)
PY
