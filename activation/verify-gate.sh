#!/usr/bin/env bash
# Grouped exact public checker replay: one warm FC and pinned untouched OMA template per shard.
# Each actual proof runs in its own 12GiB/no-swap memory scope; one failed proof does not
# cancel unrelated required siblings. Verify latest accepted/current-live dedup before launch.
set -euo pipefail
umask 077
if [[ $# != 4 ]]; then echo "Usage: PKG ABSOLUTE_NEW_WORK GATE_ID VERIFIED_CLOSURE"; exit 64; fi
pkg="$(cd "$1" && pwd)"
run="$2"; shard="$3"; selector="$(realpath "$4")"; [[ $run == /* && "$shard" = 331-gated ]]
[[ ! -e "$run" ]] || { echo 'Provide dedicated new work directory'; exit 64; }
mkdir -p "$run"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
echo 'ceffa21756da9f340fae0092e744b4266b6250b3684ea0fe44061f543c5a386f  '"$pkg/SHA256SUMS" | sha256sum -c -
echo '9b43d52c718050454415ad20fcf627912fb5686d7d24c1e43351abd9a1b16f91  '"$selector" | sha256sum -c -
(cd "$pkg"; sha256sum -c SHA256SUMS)
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
python3 - "$pkg" "$shard" "$run/keys.txt" "$selector" <<'PY'
import pathlib,sys,json,hashlib
pkg,shard,out,selector=pathlib.Path(sys.argv[1]),sys.argv[2],pathlib.Path(sys.argv[3]),pathlib.Path(sys.argv[4])
c=json.loads((pkg/'cases.json').read_bytes());m=json.loads(selector.read_bytes());idx=json.loads((pkg/'SOURCE-PACK-INDEX.json').read_bytes())['files'];cov=json.loads((pkg/'PACK-COVERAGE.json').read_bytes())['caseInfo']
gate='square5_delivery331'; assert shard=='331-gated' and m['gate']==gate and m['noMissing']
assert m['sourcePack']=='89832177225076df722182f2b11dc41376ad97cd' and m['acceptedReceiptRef']=='b879285c8886f09d4184e6b232211752ac0f16d5'
assert c[gate]==m['gateSource'] and c[gate]['sha256']=='0347ec00fcd307622f5a13e32bd9db33b986d5cace4b9bca81bbfbbd07069528'
assert m['actualPrerequisiteScopes']==340 and m['actualPrerequisiteOldNodes']==466
assert [x['key'] for x in m['children']]==[gate+'1',gate+'2']
expected=[('1f9acbb804f1409861fc358178da63d421ec712d',217,169),('b879285c8886f09d4184e6b232211752ac0f16d5',249,171)]
for row,(ref,old,n) in zip(m['children'],expected):
    k=row['key'];a=row['closure'];assert row['ref']==ref and a['root']==k and a['completeNoMissing'] and a['wholeOldNodes']==old and a['wholeEffectiveScopes']==n
    assert hashlib.sha256((json.dumps(a,indent=2)+'\n').encode()).hexdigest()==row['closureSHA']
    q=a['acceptedGate']['results'][0];assert q['key']==k and q['status']=='accepted' and q['guard'] and not set(q['axioms'])-{'propext','Classical.choice','Quot.sound'}
    assert q['sourceSHA']==c[k]['sha256'] and q['orderedAncestorDigest']==cov[k]['orderedAncestorDigest']
out.write_text(gate+'\n')
print('EXACT_GATED_JOIN',gate,'both complete actual child trees 340 scopes,466 old nodes')
PY
bash "$pkg/check-leaves.sh" probe "$run" 2>&1 | tee "$run/01-probe.log"
bash "$pkg/check-leaves.sh" warm "$run" 2>&1 | tee "$run/02-warm.log"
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
oma="$run/oma-pinned"
test ! -e "$oma"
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
mkdir "$run/receipts"

cat > "$run/one.sh" <<'ONE_SH'
#!/usr/bin/env bash
set -euo pipefail
key="$1";pkg="$2";run="$3";oma="$4";dest="$run/receipts/$key";rc=0
  mkdir "$dest"
  cp -a "$oma" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
  candidate='' ; id=''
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

ONE_SH
bash -n "$run/one.sh"
result=0
while IFS= read -r key; do
  clean_generated || exit 3
  echo "Q7_GROUP_BEGIN $key $(date -u)"
  rc=0
  sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,GH_TOKEN,OMA_FC,OMA_LINT_BASE systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$run/one.sh" "$key" "$pkg" "$run" "$oma" || rc=$?
  echo "Q7_GROUP_END $key $rc"
  if (( rc != 0 )); then
    result=1
    for l in lint.log check.log; do [[ ! -f "$run/receipts/$key/$l" ]] || tail -c 2000 "$run/receipts/$key/$l"; done
  fi
done < "$run/keys.txt"
exit "$result"
