#!/usr/bin/env bash
# Exact one midpoint4251 root standard warm official checker. No solver/submission.
set -euo pipefail
umask 077
[[ $# = 3 ]]
pkg="$(cd "$1" && pwd)";run="$2";oma="$3"
[[ "$run" == /* && ! -e "$run" ]]
mkdir -p "$run/receipts"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
export OMA_FC="$run/FC" OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
echo '8a149b57a6c16aa0165fa44d92425f3bb9e120f2b0a423fcff9c635350faf862  '"$pkg/PILOT-SCOPE.json" |sha256sum -c -
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
while read -r blob checksum name;do
  test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$name")" = "$blob"
  test "$(git -C "$oma" hash-object "$oma/$name")" = "$blob"
  printf '%s  %s\n' "$checksum" "$oma/$name" |sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
python3 - "$pkg" "$run/keys.txt" <<'PY'
import pathlib,json,sys,hashlib
p,o=map(pathlib.Path,sys.argv[1:])
m=json.loads((p/"PILOT-SCOPE.json").read_bytes());c=json.loads((p/"cases.json").read_bytes())
ks=["u19_sixth_root1","u19_sixth_root2","u19_sixth_root3","u19_sixth_root4","u19_sixth_root5","u19_sixth_root6"]
assert list(c)==ks==m["selector"] and c==m["cases"]
for i,k in enumerate(ks):
    x=c[k]
    assert x["requires"]==[j for j in ks[:i] if c[j]["file"] in x["inputs"]]
    assert len(x["inputs"]) in (15,16,17,18)
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==x["sha256"]
    assert all(c[j]["file"] in x["inputs"] for j in x["requires"])
    assert all((p/a).is_file() for a in x["inputs"])
o.write_text("\n".join(ks)+"\n")
print("EXACT_SEQUENTIAL_SCOPE",*ks)
PY
if [[ "${PLAN_ONLY:-0}" = 1 ]];then exit 0;fi
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
bash "$pkg/check-leaves.sh" probe "$run" 2>&1|tee "$run/01-probe.log"
bash "$pkg/check-leaves.sh" warm "$run" 2>&1|tee "$run/02-warm.log"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" |grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$'|grep -q .;then printf 'Unexpected FC changes:\n%s\n' "$statuses";return 1;fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
  for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]]||mv "$fc/$d" "$save/$d";done
  test -z "$(git -C "$fc" status --porcelain)"
}
cat > "$run/one.sh" <<'ONE_SH'
#!/usr/bin/env bash
set -euo pipefail
key="$1";pkg="$2";run="$3";oma="$4";dest="$run/receipts/$key"
mkdir "$dest"
cp -a "$oma" "$dest/oma"
cd "$dest/oma"
python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
candidate=$(cat "$dest/tests/candidate");id=$(cat "$dest/tests/identifier")
cmp "$candidate" "$pkg/$candidate"
test ! -e .oma/verdict.json
rc=0
/usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" >"$dest/check.log" 2>&1 || rc=$?
echo "Client exit $rc" >> "$dest/check.log"
if [[ -f .oma/verdict.json ]];then mv .oma/verdict.json "$dest/verdict.json";fi
cmp "$candidate" "$pkg/$candidate"
test "$rc" = 0
python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):raise SystemExit(1)
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
if not m or 'OMA guard: ok' not in v['log'] or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound',''}:raise SystemExit('Unexpected audit')
PY
cd "$dest"
sha256sum check.log lint.log metrics.txt verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
sha256sum --quiet -c checked.sha256
echo "Q7_ACCEPTED $key"
ONE_SH
bash -n "$run/one.sh"
while IFS= read -r key;do
  clean_generated || exit 3
  python3 - "$pkg" "$run" "$key" <<'PY'
import json,pathlib,sys,subprocess
p,r=map(pathlib.Path,sys.argv[1:3]);k=sys.argv[3];c=json.loads((p/"cases.json").read_bytes())
for req in c[k]["requires"]:
 d=r/"receipts"/req
 assert json.loads((d/"verdict.json").read_bytes())["verdict"]=="accepted"
 subprocess.run(["sha256sum","--quiet","-c","checked.sha256"],cwd=d,check=True)
PY
  echo "Q7_BEGIN $key $(date -u)"
  rc=0
  # Dedicated HF cpu-upgrade VM: a single unchanged checker at a time.
  timeout --signal=TERM --kill-after=30s 2400 bash "$run/one.sh" "$key" "$pkg" "$run" "$oma" || rc=$?
  python3 - "$run/receipts/$key" "$key" "$rc" <<'PY'
import pathlib,sys,hashlib,json,base64,gzip,re
p=pathlib.Path(sys.argv[1]);k=sys.argv[2];rc=int(sys.argv[3])
names=['check.log','lint.log','metrics.txt','verdict.json','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json','tests/candidate','checked.sha256']
raw={f:(p/f).read_bytes() for f in names if (p/f).is_file()}
if any(re.search(rb'gh[pousr]_|github_pat_|sk-proj-|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----',b) for b in raw.values()):raise SystemExit('RECEIPT_SECRET_SCAN_REJECTED')
if rc==0:
 assert set(raw)==set(names)
 for row in raw['checked.sha256'].decode().splitlines():
  h,f=row.split('  ',1);assert hashlib.sha256(raw[f]).hexdigest()==h
 v=json.loads(raw['verdict.json']);assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log']
 assert set(re.search(r'axioms: \[([^]]+)\]',v['log'])[1].replace('\n','').replace(' ','').split(','))<= {'propext','Classical.choice','Quot.sound'}
payload=gzip.compress(json.dumps({f:base64.b64encode(b).decode() for f,b in raw.items()},sort_keys=True,separators=(',',':')).encode(),mtime=0)
h=hashlib.sha256(payload).hexdigest();enc=base64.b64encode(payload).decode();chunks=[enc[i:i+3000]for i in range(0,len(enc),3000)]
for i,ch in enumerate(chunks,1):print('Q7_U19_HF_RECEIPT' if rc==0 else 'Q7_U19_HF_REJECTED',k,h,f'{i}/{len(chunks)}',ch,flush=True)
PY
  echo "Q7_END $key $rc"
  if ((rc!=0));then
    for l in lint.log check.log;do [[ ! -f "$run/receipts/$key/$l" ]]||tail -c 3000 "$run/receipts/$key/$l";done
    echo "FAIL_STOP $key further scopes withheld";exit "$rc"
  fi
  (cd "$run/receipts/$key";sha256sum --quiet -c checked.sha256)
done < "$run/keys.txt"
echo "U19_SIXTH_ROOT6_ACTUAL_ACCEPTED"
