#!/usr/bin/env bash
# Public-only clean Linux verifier. No PR, private banks, or checker changes.
set -euo pipefail
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1
OMA_PIN=26b4f6bc54ca49aa93a9f51111849daac01d9519
FC_PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATH_PIN=0df444a360eaa60ab8c11dca51a86af692955474
SOURCE_PIN=e794c84f9bf449fa615a9829b70926aa94e8e159
LEAN_COMMIT=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
ROOT="$PWD/q7-c6-triangle-clean"; if [ "$#" -gt 0 ];then ROOT="$1";fi
mkdir -p "$ROOT"; ROOT=$(realpath "$ROOT")
OMA="$ROOT/oma"; FC="$ROOT/fc"; SRC="$ROOT/source"; EVIDENCE="$ROOT/receipts"
mkdir -p "$SRC" "$EVIDENCE"
trap 'rc=$?; printf "PUBLIC_RUN_EXIT %s\n" "$rc"' EXIT
fail() { printf 'PUBLIC_INFRA_FAULT %s\n' "$*" >&2; exit 2; }
for c in git curl python3 sha256sum tar timeout; do command -v "$c" >/dev/null || fail "missing executable $c"; done
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null|grep -Fq "$LEAN_COMMIT";then
  command -v zstd >/dev/null || fail "zstd or pinned Lean is required"
  curl --fail --location --retry 2 --silent --show-error \
    https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst \
    -o "$ROOT/lean.tar.zst"
  tar --zstd -xf "$ROOT/lean.tar.zst" -C "$ROOT"
  export PATH="$ROOT/lean-4.33.1-linux/bin:$PATH"
fi
lean --version |grep -F "$LEAN_COMMIT" || fail "Lean commit mismatch"
command -v lake >/dev/null || fail "Lake missing"
base=SnakeInBox.snake_small_dimensions
first="$base.R1"; second="$first.H2.R1"; third="$second.H2.R2"; high="$third.H2.R1"
six="$high.H2.R1"; triangle="$six.H1.R1"; r1="$triangle.H1.R1"; r2="$triangle.H2.R1"; geom="$r2.H3"
raw="https://raw.githubusercontent.com/patriciomvera/snake_box/$SOURCE_PIN"
delivery="checkpoints/q7-derived/c6-triangle-reuse/delivery"
fetch() { local remote=$1 localfile=$2; mkdir -p "$(dirname "$localfile")"; curl --fail --location --retry 2 --silent --show-error "$remote" -o "$localfile"; }
if [ ! -d "$OMA/.git" ];then
  git init -q "$OMA"
  git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
  git -C "$OMA" config remote.origin.promisor true
  git -C "$OMA" config remote.origin.partialclonefilter blob:none
  git -C "$OMA" fetch --depth=1 --filter=blob:none -q origin "$OMA_PIN"
  git -C "$OMA" sparse-checkout init --no-cone
  printf 'tools/*\ndata/catalog.json\ndata/twins.json\n%s\n%s\n%s\n%s\n' \
    "reductions/$first.lean" "reductions/$second.lean" "reductions/$third.lean" "reductions/$high.lean" |git -C "$OMA" sparse-checkout set --no-cone --stdin
  git -C "$OMA" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$OMA" rev-parse HEAD)" = "$OMA_PIN" || fail "OMA pin mismatch"
if [ ! -d "$FC/.git" ];then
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
( cd "$OMA"; sha256sum tools/check.sh tools/lint.py tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean ) > "$EVIDENCE/checker.sha256"
fetch "$raw/checkpoints/h2-seven/reductions/$six.lean" "$OMA/reductions/$six.lean"
fetch "$raw/checkpoints/q7-twenty/reductions/$triangle.lean" "$OMA/reductions/$triangle.lean"
( cd "$OMA"; printf '%s  %s\n' 2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a "reductions/$six.lean" 594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa "reductions/$triangle.lean" |sha256sum -c )
for file in "reductions/$r1.lean" "reductions/$r2.lean" "proofs/$geom.lean";do fetch "$raw/$delivery/$file" "$SRC/$file"; done
( cd "$SRC"; printf '%s  %s\n' ec495a428db4c1494468f03e0fd7c5626adfe1e2caeb397dfe4bc217f3aa70de "reductions/$r1.lean" 7db059e884247cb11d5fac9261e7e070a6c0bc8273bb2f4808c631f1ef09d274 "reductions/$r2.lean" 09750a6c4533a82cff4a8af2ade796ac6479bc8546ab5cf5abd22165932c4e79 "proofs/$geom.lean" |sha256sum -c )
mkdir -p "$OMA/proofs"; cp "$SRC"/reductions/*.lean "$OMA/reductions/"; cp "$SRC"/proofs/*.lean "$OMA/proofs/"
( cd "$OMA"; sha256sum "reductions/$first.lean" "reductions/$second.lean" "reductions/$third.lean" "reductions/$high.lean" "reductions/$six.lean" "reductions/$triangle.lean" "reductions/$r1.lean" "reductions/$r2.lean" "proofs/$geom.lean" ) > "$EVIDENCE/inputs.sha256"
# Require an actual ready cache. A missing cache is a fault, not a cold rebuild.
if [ ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ];then
  echo "PUBLIC_STAGE cache_get"
  ( cd "$FC"; timeout 1200 lake exe cache get > "$EVIDENCE/cache.log" 2>&1 ) || { tail -c 2000 "$EVIDENCE/cache.log"; fail "official Mathlib cache preparation failed"; }
fi
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = "$MATH_PIN" || fail "Mathlib source pin mismatch"
printf 'import Mathlib\n#check Nat\n' > "$ROOT/WarmProbe.lean"
( cd "$FC"; timeout 600 lake env lean "$ROOT/WarmProbe.lean" > "$EVIDENCE/readiness.log" 2>&1 ) || { tail -c 2000 "$EVIDENCE/readiness.log"; fail "pinned imported Mathlib not ready"; }
echo "PUBLIC_STAGE import_Mathlib_ready"
# Prewarm actual ancestors once, outside the timed submission check.
mkdir -p "$FC/OMAReductions"
python3 - "$OMA/reductions" "$FC" <<'PY'
from pathlib import Path
import sys,re,shutil
src,fc=map(Path,sys.argv[1:])
for p in src.glob("*.lean"):
    shutil.copyfile(p,fc/"OMAReductions"/("R_"+re.sub(r"[^A-Za-z0-9]","_",p.stem)+".lean"))
lake=fc/"lakefile.toml"; text=lake.read_text()
if 'name = "OMAReductions"' not in text:
    lake.write_text(text+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
parent_module=OMAReductions.R_$(printf '%s' "$triangle"|tr '.' '_')
python3 -I "$OMA/tools/lint.py" --merged "$FC" "$parent_module" > "$EVIDENCE/merged-lint.json" || fail "merged ancestry lint refused"
echo "PUBLIC_STAGE warm_actual_ancestors $parent_module"
( cd "$FC"; timeout 3600 lake build "$parent_module" > "$EVIDENCE/ancestor-warm.log" 2>&1 ) || { tail -c 2000 "$EVIDENCE/ancestor-warm.log"; fail "ancestor prewarm failed (candidate not reached)"; }
export OMA_FC="$FC" OMA_LINT_MERGED=1
check_one() {
  local file=$1 name rc=0; name=$(basename "$file")
  ( cd "$OMA"; bash tools/check.sh "$file" "$EVIDENCE/$name.verdict.json" > "$EVIDENCE/$name.log" 2>&1 ) || rc=$?
  test -s "$EVIDENCE/$name.verdict.json" || fail "missing checker receipt for $name"
  python3 - "$EVIDENCE/$name.verdict.json" "$OMA/$file" "$rc" <<'PY'
import json,sys,hashlib,re,base64
vfile,source,rc=sys.argv[1:]
data=open(vfile,'rb').read();v=json.loads(data);s=open(source,'rb').read();log=v.get('log','')
axioms=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
h=hashlib.sha256(data).hexdigest()
print("PUBLIC_VERDICT "+json.dumps({"file":v.get("file"),"verdict":v.get("verdict"),"reason":v.get("reason"),"source_sha256":hashlib.sha256(s).hexdigest(),"guard":"OMA guard: ok" in log,"axioms":axioms,"exit":int(rc),"receipt_sha256":h},ensure_ascii=False))
enc=base64.b64encode(data).decode()
chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
for i,chunk in enumerate(chunks,1):print(f"PUBLIC_RECEIPT_B64 {h} {i}/{len(chunks)} {chunk}")
if v.get("verdict")=="fault":sys.exit(2)
if v.get("verdict")!="accepted":sys.exit(1)
PY
}
check_one "reductions/$r1.lean"
check_one "reductions/$r2.lean"
check_one "proofs/$geom.lean"
( cd "$EVIDENCE"; find . -type f ! -name SHA256SUMS -print0 |sort -z|xargs -0 sha256sum ) > "$EVIDENCE/SHA256SUMS"
printf 'PUBLIC_MANIFEST\n'; cat "$EVIDENCE/SHA256SUMS"
echo "PUBLIC_STAGE complete: staged reductions and geometry child; original G obligations still pending"
