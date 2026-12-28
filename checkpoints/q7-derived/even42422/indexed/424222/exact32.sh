#!/usr/bin/env bash
# Only public pinned C4 even 000356 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
shard=$1
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$pkg" "$run"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import subprocess,sys,hashlib,json,os,shutil,concurrent.futures
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg'
groups={"joins":["424222112","424222113","424222141","4242221211","4242221311"],"west":["42422221113","424222222","4242223122","42422231114","4242222122","42422221123","42422221122","424222311132","42422231213"],"east":["42422221121","424222311124","42422231212","4242223211","42422221211","42422231123","42422231122","42422221114","4242222212"],"central":["42422231121","424222311131","42422231211","424222322","42422221212","42422222111","42422222112","4242223212","42422222113"]}
url='https://raw.githubusercontent.com/patriciomvera/snake_box/85bca1140aa0f310a9e1e42de8b22e6ba641e288/checkpoints/q7-derived/even42422/indexed/424222/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
raw=fixed('batch32/SHA256SUMS','e7b59e07968d9e1e3543c0fbd8337274afc590f0dcb2285b18a0130d86fb8cf7')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
def fetch(f):
 p=out/f;p.parent.mkdir(exist_ok=True);p.write_bytes(fixed('batch32/'+f,pins[f]))
with concurrent.futures.ThreadPoolExecutor(3)as pool:list(pool.map(fetch,sorted(pins)))
(out/'SHA256SUMS').write_bytes(raw)
batch=json.loads((out/'batch32.json').read_bytes());cases=json.loads((out/'cases.json').read_bytes())
ledger=json.loads(fixed('batch6-verification/result.json','1b48a36745a97c54d9ad0975a52b30f6d70fecda00a56adedc74784ad347bba9'))['rows']
assert len(ledger)==246 and sum(r['accepted']for r in ledger.values())==183
ids=sum(groups.values(),[])
assert len(set(ids))==len(ids)==32 and ids==batch['order']
assert set(cases)=={'even4_delivery'+k for k in ids} and not {'42422241113'}&set(ids)
assert batch['checker']==(out/'oma-main.txt').read_text().strip()=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
with (work/'schedule').open('w')as fp:
 for k in ids:
  v=batch['rows'][k];key='even4_delivery'+k;c=cases[key];r=ledger[k]
  assert not r['accepted'] and c['target']==v['target']==r['target'] and c['file']==v['file']==r['file']
  assert pins[c['file']]==v['source']==c['sha256'] and v['bytes']<=524288
  assert [[f,pins[f]]for f in c['inputs']]==v['parents']
  a=[pins[f]for f in c['inputs']];h=a[0]
  for t in a[1:]+[v['source']]:h=sha(bytes.fromhex(h+t))
  assert h==v['ordered_chain']
  if k in groups['joins']:
   assert v['source']==r['source'] and sorted(t['id'] for t in v['descendants'])==sorted(x for x in ledger if x!=k and x.startswith(k))
   assert r['children']==[p['id'] for p in v['prerequisites']] and c['subgoals']==len(r['children'])>0
   for p in v['descendants']:
    child=ledger[p['id']]
    assert child['closed'] and child['accepted'] and child['guard']=='ok' and child['source']==p['source'] and child['verdict']==p['verdict_sha256'] and child['job']==p['job']
  else:assert not r['children'] and not c['subgoals'] and not v['descendants']
  if k in groups[g]:
   print('Q7_LINEAGE',key,v['source'],*a)
   print(key,0,file=fp)
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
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

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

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
source_tree=$oma
cd "$out"

one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

declare -A passed=()
result=0
while read -r -u 9 key arity; do
  blocked=0
  for ((i=1;i<=arity;i++));do
    child="$key$i"
    if [[ -z ${passed[$child]:-} ]];then blocked=1;continue;fi
    (cd "$out/$child" && sha256sum --quiet -c checked.sha256) || blocked=1
  done
  if [[ $blocked == 1 ]];then echo "Q7_BLOCKED $key";result=1;continue;fi
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_HF_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_HF_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    passed[$key]=1
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done 9<"$work/schedule"
exit "$result"
