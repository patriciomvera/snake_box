#!/usr/bin/env bash
# Run in a fresh unpacked source package, using pinned Lean 4.33.1. No private
# imports, path search, or trust in previous .olean files. Every source SHA is
# checked first. Compile group blocks once, reusing only this run's outputs.
set -euo pipefail
g=${1:?group G7 G9 G11 G25 G33}
: "${LEAN:=lean}"
"$LEAN" --version | grep -F '4.33.1'
case "$g" in G7|G9|G11|G25|G33) ;; *) exit 2;; esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
out="${OUT:-$here/build/$g}"
mkdir -p "$out"; out=$(cd "$out" && pwd)
export LEAN_PATH="$out:$here:$here/rup-groups/$g"
python3 - "$g" <<'PY'
from pathlib import Path
import sys,json,hashlib
d=Path('rup-groups')/sys.argv[1];m=json.load(open(d/'manifest.json'))
for f,h in m['source_sha256'].items():
 with (d/f).open('rb')as s:assert hashlib.file_digest(s,'sha256').hexdigest()==h, f
print('SOURCE MANIFEST OK',sys.argv[1],len(m['source_sha256']))
PY
check() {
 local p=$1 name
 name=$(basename "$p" .lean)
 # Do not reuse unexpected artifacts from outside this fresh output root.
 local log="$out/$name.log"
 printf '%s %s\n' "$(date -u +%FT%TZ)" "$name" | tee -a "$out/sequence.log"
 if command -v /usr/bin/time >/dev/null 2>&1; then
   /usr/bin/time -f 'elapsed=%e maxrss_kib=%M exit=%x' "$LEAN" -j1 -M"${LEAN_MEM_MB:-12000}" -s65536 -Dexponentiation.threshold=512 -DmaxRecDepth=32768 -o "$out/$name.olean" "$p" >"$log" 2>&1
 else
   "$LEAN" -j1 -M"${LEAN_MEM_MB:-12000}" -s65536 -Dexponentiation.threshold=512 -DmaxRecDepth=32768 -o "$out/$name.olean" "$p" >"$log" 2>&1
 fi
 if grep -E 'sorryAx|depends on axioms:.*(sorry|native_decide|unsafe)' "$log"; then exit 3; fi
 printf 'CHECKED %s %s\n' "$(sha256sum "$p" | cut -d ' ' -f1)" "$name" | tee -a "$out/receipts.log"
}
for f in ForkEvidence SixRootModel Store4Core SeedRules RupReplay5 TriangleRup; do check "$here/$f.lean"; done
d="$here/rup-groups/$g"
check "$d/${g}Config.lean"
check "$d/${g}Roots.lean"
for f in "$d"/"${g}RootPart"*.lean; do check "$f"; done
check "$d/${g}RootProof.lean"
for f in "$d"/"${g}D"[0-9]*.lean; do check "$f"; done
for f in "$d"/"${g}B"[0-9]*.lean; do check "$f"; done
for f in "$d"/"${g}A"[0-9]*.lean; do check "$f"; done
for f in "$d"/"${g}J"[0-9]*.lean; do check "$f"; done
check "$d/${g}Done.lean"
grep -F "'Q7Direct.$g.done' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/${g}Done.log"
printf 'GROUP_KERNEL_ACCEPTED %s %s\n' "$g" "$(sha256sum "$d/${g}Done.lean"|cut -d ' ' -f1)"
