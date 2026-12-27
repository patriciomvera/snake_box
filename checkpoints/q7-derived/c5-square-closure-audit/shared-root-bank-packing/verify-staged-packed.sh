#!/usr/bin/env bash
# Execute explicitly staged packed group package on a dedicated existing pinned FC
# or a dedicated clean new FC. Never invoked automatically. Reconcile actual accepted
# and live keys against current global ledger before staging and executing.
set -euo pipefail
umask 077
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unset GH_TOKEN GITHUB_TOKEN
export PATH="$HOME/.elan/bin:$PATH"
if [[ $# -lt 2 || $# -gt 3 || ( $# == 3 && $3 != --warm ) ]]; then echo "Usage: STAGED_PKG ABSOLUTE_RUN_DIR [--warm]"; exit 64; fi
pkg="$(cd "$1" && pwd)"
[[ $2 == /* ]]
test -f "$pkg/keys.txt"
(cd "$pkg"; sha256sum -c SHA256SUMS)
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
python3 - "$pkg" <<'PY'
import pathlib,json,sys
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases.json').read_bytes());ks=(p/'keys.txt').read_text().splitlines()
assert ks and len(ks)==len(set(ks)) and list(c)==ks
assert all(c[k]['subgoals']==0 and c[k]['file'].startswith('proofs/') for k in ks)
PY
run="$2"
if [[ "${3:-}" == "--warm" ]]; then
  test -d "$run/FC/.lake"; test "$(git -C "$run/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test -z "$(git -C "$run/FC" status --porcelain)"
  (cd "$run/FC"; sha256sum -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
   python3 -B "$pkg/pins.py"; lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
else
  mkdir -p "$run"
  bash "$pkg/check-leaves.sh" probe "$run"
  bash "$pkg/check-leaves.sh" warm "$run"
fi
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}
# Fetch one pinned checker checkout as in original check-leaves.sh, then clone it per case.
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
oma="$(mktemp -d "$run/oma-pinned.XXXXXXXX")"
git init -q "$oma"
cd "$oma"
git remote add origin https://github.com/lefttosolve2/open-math-agents.git
for wait_time in 0 30 60 120; do
    sleep "$wait_time"
    if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
done
python3 -B "$pkg/fetch-inputs.py"
cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
git checkout -q --detach "$OMA_LINT_BASE"
test "$(git rev-parse HEAD)" = "$OMA_LINT_BASE"
receipts="$(mktemp -d "$run/packed-receipts.XXXXXXXX")"
echo "PACKED_RECEIPT_DIRECTORY $receipts"
one() {
  set -euo pipefail
  local key="$1" dest="$receipts/$1" rc=0
  mkdir "$dest"
  cp -a "$oma" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
  local candidate id
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  test ! -e .oma/verdict.json
  bash tools/oma.sh check "$id" > "$dest/check.log" 2>&1 || rc=$?
  echo "Client exit $rc" >> "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PY
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  sha256sum -c checked.sha256 >/dev/null
  python3 - "$key" "$dest" <<'PY'
import base64,gzip,pathlib,sys
key,p=sys.argv[1],pathlib.Path(sys.argv[2])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    data=base64.b64encode(gzip.compress((p/f).read_bytes(),mtime=0)).decode()
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
  echo "Q7_HF_ACCEPTED $key"
}
result=0
while IFS= read -r key; do
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key")
  rc=$?
  set -e
  if [[ $rc != 0 ]]; then
    echo "Q7_HF_UNVERIFIED $key exit=$rc"
    if [[ -f "$receipts/$key/verdict.json" ]]; then
      python3 - "$key" "$receipts/$key/verdict.json" <<'PY'
import gzip,base64,sys,pathlib
b=base64.b64encode(gzip.compress(pathlib.Path(sys.argv[2]).read_bytes(),mtime=0)).decode()
c=[b[i:i+3000] for i in range(0,len(b),3000)]
for i,x in enumerate(c,1): print('Q7_HF_REJECTED_RECEIPT',sys.argv[1],i,len(c),x,flush=True)
PY
    fi
    for l in lint.log check.log; do [[ ! -f "$receipts/$key/$l" ]] || tail -c 2000 "$receipts/$key/$l"; done
    result=1
  fi
done < "$pkg/keys.txt"
# Highly redundant receipt files also compressed jointly to fit the tail. Monitor per-case output while running.
python3 - "$receipts" <<'PY'
import pathlib,json,base64,gzip,sys
p=pathlib.Path(sys.argv[1])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
out={}
for d in sorted(p.iterdir()):
    if (d/'checked.sha256').exists():
        out[d.name]={f:base64.b64encode((d/f).read_bytes()).decode() for f in files}
# Compress textual original files once across cases, not already compressed per-file data.
raw={k:{f:base64.b64decode(v).decode() for f,v in a.items()} for k,a in out.items()}
data=base64.b64encode(gzip.compress(json.dumps(raw,separators=(',',':')).encode(),mtime=0)).decode()
if len(data)>65000:
    print('Q7_HF_BATCH_TOO_LARGE use live per-case receipts',len(data))
else:
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_BATCH_RECEIPTS',i,len(chunks),c,flush=True)
print('Q7_HF_BATCH_END',len(out),'accepted')
PY
exit "$result"
