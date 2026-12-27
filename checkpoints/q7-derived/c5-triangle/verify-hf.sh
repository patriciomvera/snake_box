#!/usr/bin/env bash
# Public-only clean Linux checker wrapper. No private inputs, no submission, no token, no workflow dispatch.
set -euo pipefail
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1
OMA_PIN=26b4f6bc54ca49aa93a9f51111849daac01d9519
FC_PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATH_PIN=0df444a360eaa60ab8c11dca51a86af692955474
SOURCE_PIN=be1eb6b94cc459b1416bf130e152140ddee8309d
LEAN_COMMIT=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
ROOT="${1:-$PWD/q7-c5-triangle-clean}"; mkdir -p "$ROOT"; ROOT=$(realpath "$ROOT")
OMA="$ROOT/oma"; FC="$ROOT/fc"; PKG="$ROOT/package"; EVIDENCE="$ROOT/receipts"
mkdir -p "$PKG" "$EVIDENCE"
trap 'rc=$?; printf "PUBLIC_RUN_EXIT %s\n" "$rc"' EXIT
fail() { printf 'PUBLIC_INFRA_FAULT %s\n' "$*" >&2; exit 2; }
for c in git curl python3 sha256sum tar timeout; do command -v "$c" >/dev/null || fail "missing executable $c"; done
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null|grep -Fq "$LEAN_COMMIT"; then
  command -v zstd >/dev/null || fail "zstd or pinned Lean is required"
  curl --fail --location --retry 2 --silent --show-error \
    https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o "$ROOT/lean.tar.zst"
  tar --zstd -xf "$ROOT/lean.tar.zst" -C "$ROOT"
  export PATH="$ROOT/lean-4.33.1-linux/bin:$PATH"
fi
lean --version | grep -F "$LEAN_COMMIT" || fail "Lean commit mismatch"
command -v lake >/dev/null || fail "Lake missing"
raw="https://raw.githubusercontent.com/patriciomvera/snake_box/$SOURCE_PIN/checkpoints/q7-derived/c5-triangle/ready"
fetch() { local remote=$1 dest=$2; mkdir -p "$(dirname "$dest")"; curl --fail --location --retry 2 --silent --show-error "$remote" -o "$dest"; }
fetch "$raw/SHA256SUMS" "$PKG/SHA256SUMS"
while read -r h file; do
  [[ "$h" =~ ^[0-9a-f]{64}$ ]] || fail "invalid package manifest hash"
  [[ "$file" =~ ^\./[A-Za-z0-9_./-]+$ && "$file" != *..* ]] || fail "invalid package path"
  path="${file#./}"; fetch "$raw/$path" "$PKG/$path"
done < "$PKG/SHA256SUMS"
(cd "$PKG"; sha256sum -c SHA256SUMS) > "$EVIDENCE/source-readiness.log"
echo "PUBLIC_STAGE exact_source_verified $SOURCE_PIN"
if [ ! -d "$OMA/.git" ]; then
  git init -q "$OMA"
  git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
  git -C "$OMA" config remote.origin.promisor true
  git -C "$OMA" config remote.origin.partialclonefilter blob:none
  git -C "$OMA" fetch --depth=1 --filter=blob:none -q origin "$OMA_PIN"
  git -C "$OMA" sparse-checkout init --no-cone
  printf 'tools/*\ndata/catalog.json\ndata/twins.json\n' | git -C "$OMA" sparse-checkout set --no-cone --stdin
  git -C "$OMA" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$OMA" rev-parse HEAD)" = "$OMA_PIN" || fail "OMA pin mismatch"
(cd "$OMA"; sha256sum -c <<'SUMS'
94de7ad03c0ac93716a859b4053379bd899a6c380af38ecccdfb4434e1b2df8d  tools/check.sh
70e3658c0e428ed840c2f5e7a595307d78a85611e0a955880504933cd3c2bc22  tools/lint.py
SUMS
sha256sum tools/check.sh tools/lint.py tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean) > "$EVIDENCE/checker.sha256"
if [ ! -d "$FC/.git" ]; then
  git init -q "$FC"
  git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$FC" fetch -q --depth=1 origin "$FC_PIN"
  git -C "$FC" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN" || fail "formal-conjectures pin mismatch"
python3 - "$FC/lake-manifest.json" "$MATH_PIN" <<'PY'
import json,sys
j=json.load(open(sys.argv[1]))
assert next(p['rev'] for p in j['packages'] if p['name']=='mathlib')==sys.argv[2]
print("PUBLIC_PINNED_MATHLIB",sys.argv[2])
PY
if [ ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo 'PUBLIC_STAGE cache_get'
  (cd "$FC"; timeout 1200 lake exe cache get > "$EVIDENCE/cache.log" 2>&1) || { tail -c 2000 "$EVIDENCE/cache.log"; fail "official Mathlib cache preparation failed"; }
fi
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = "$MATH_PIN" || fail "Mathlib source pin mismatch"
printf 'import Mathlib\n#check Nat\n' > "$ROOT/WarmProbe.lean"
(cd "$FC"; timeout 600 lake env lean "$ROOT/WarmProbe.lean" > "$EVIDENCE/readiness.log" 2>&1) || { tail -c 2000 "$EVIDENCE/readiness.log"; fail "pinned Mathlib import not ready"; }
echo 'PUBLIC_STAGE import_Mathlib_ready'
# Prewarm only the exact actual original parent imported by both R2 reductions.
PRE="$ROOT/prewarm"; mkdir -p "$PRE/reductions" "$FC/OMAReductions"
cp "$PKG"/ancestry/*.lean "$PRE/reductions/"
python3 - "$FC/lakefile.toml" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]); t=p.read_text()
if 'name = "OMAReductions"' not in t:
 p.write_text(t+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
parent=OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
(cd "$FC"; timeout 60 lean --run "$OMA/tools/oma_stage.lean" "$PRE" "$parent" > "$EVIDENCE/ancestor-stage.log" 2>&1) || { tail -c 2000 "$EVIDENCE/ancestor-stage.log"; fail "exact ancestor staging failed"; }
python3 -I "$OMA/tools/lint.py" --merged "$FC" "$parent" > "$EVIDENCE/merged-lint.json" || fail "merged ancestry lint refused"
echo "PUBLIC_STAGE warm_actual_ancestors $parent"
(cd "$FC"; timeout 3600 lake build "$parent" > "$EVIDENCE/ancestor-warm.log" 2>&1) || { tail -c 2000 "$EVIDENCE/ancestor-warm.log"; fail "ancestor prewarm failed (candidate not reached)"; }
export OMA_LINT_MERGED=1
rc=0
bash "$PKG/RUN-CHECKER.sh" "$OMA" "$FC" "$EVIDENCE/checks" > "$EVIDENCE/runner.log" 2>&1 || rc=$?
python3 - "$EVIDENCE" "$rc" <<'PY'
from pathlib import Path
import json,sys,hashlib,re,base64
root=Path(sys.argv[1]);rc=int(sys.argv[2]);check=root/'checks'
verdicts=sorted(check.glob('*.verdict.json'))
for p in verdicts:
 data=p.read_bytes();v=json.loads(data);src=check/'stage'/v['file'];log=v.get('log','');h=hashlib.sha256(data).hexdigest()
 axioms=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
 print("PUBLIC_VERDICT "+json.dumps({"file":v.get("file"),"verdict":v.get("verdict"),"reason":v.get("reason"),"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"guard":"OMA guard: ok" in log,"axioms":axioms,"receipt_sha256":h},ensure_ascii=False))
 enc=base64.b64encode(data).decode();chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
 for i,chunk in enumerate(chunks,1):print(f"PUBLIC_RECEIPT_B64 {h} {i}/{len(chunks)} {chunk}")
for p in root.rglob('*.log'):
 data=p.read_bytes()
 if len(data)>80000:p.write_bytes(b'[log capped to final 79960 bytes]\n'+data[-79960:])
if rc or len(verdicts)!=4 or any(json.loads(p.read_text())['verdict']!='accepted' for p in verdicts):
 print('PUBLIC_CHECKER_INCOMPLETE',rc,len(verdicts));sys.exit(rc or 1)
print('PUBLIC_STAGE complete: exact R2 reductions and both geometry children; donor obligations still pending')
PY
(cd "$EVIDENCE"; find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum) > "$EVIDENCE/SHA256SUMS"
printf 'PUBLIC_MANIFEST\n'; cat "$EVIDENCE/SHA256SUMS"
