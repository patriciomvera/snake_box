#!/usr/bin/env bash
# TripleA exact public receiver. No SAT, upstream submission, credentials or paid resources.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 4 ]] || { echo 'usage: --plan|--verify-only|--run PLAN_FILE SHA256 SHARD'; exit 64; }
mode="$1"; plan="$(realpath "$2")"; plan_sha="$3"; shard="$4"
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
[[ "$plan_sha" =~ ^[0-9a-f]{64}$ ]] && test -f "$plan"
printf '%s  %s\n' "$plan_sha" "$plan" | sha256sum -c -
work=''; pkg=''; run=''
if [[ "$mode" != --plan ]]; then
  work=$(mktemp -d /tmp/q7-tripa-warm.XXXXXXXX)
  pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
  echo "Q7_A_WORK $work"
fi
python3 -I - "$plan" "$plan_sha" "$mode" "$shard" "$pkg" <<'PY'
import hashlib,json,pathlib,sys,subprocess,re,concurrent.futures
plan=pathlib.Path(sys.argv[1]);expected=sys.argv[2];mode=sys.argv[3];shard=sys.argv[4];pkg=pathlib.Path(sys.argv[5]) if sys.argv[5] else None
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
data=plan.read_bytes();assert sha(data)==expected=='0880f1a891012f8d2a1a06d5daef29e7e5ade41caf8c49034e1d18531844f0a3'
p=json.loads(data);assert p['schema']=='q7-triplea-h4-H1-final-activation-v1' and p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert p['lean']=='leanprover/lean4:v4.33.1' and p['fc']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert p['source_ref']=='74dfa3c8b5937133b3d3926071e88fa2030734a3' and p['manifest_ref']=='b24687a9f6338692673864ad01f663c4c730a729'
C=p['cases'];G=p['shards'];P=p['pins'];flat=sum(G.values(),[]);assert set(G)=={'tripa_0236','tripa_0238','tripa_0243'} and shard in G and len(flat)==len(set(flat))==len(C)==27 and set(flat)==set(C)
assert set(p['original_groups'])=={'tripa_0236','tripa_0238','tripa_0243'}
assert sum(c['subgoals']==2 for c in C.values())==12 and sum(c['subgoals']==0 for c in C.values())==15
assert len({c['target']for c in C.values()})==27
byfile={c['file']:c for c in C.values()}
for key,c in C.items():
 assert re.fullmatch(r'repair_\d{4}_\d{2}_\d{2}',key) and c['group'] in p['original_groups'] and key in p['original_groups'][c['group']]
 t=c['target'];assert t.startswith(p['root']+'.R1.H4') and c['subgoals'] in [0,2]
 f=c['file']; assert f==('reductions/'+t+'.R1.lean' if c['subgoals'] else 'proofs/'+t+'.lean')
 assert c['sha256']==P[f]['sha256'] and P[f]['bytes']<=524288
 if key in ('repair_0236_02_00','repair_0236_04_00','repair_0238_00_00','repair_0243_00_00'):
  assert P[f]['ref']=='ce3ff5203e434a367434d454fb5754b40052d649' and P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/h4-heavy/source/'+c['group']+'/'+f
 else:
  assert P[f]['ref']==p['source_ref'] and P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/h4-heavy/H1-residual-source/h4_'+key[7:14]+'/'+f
 assert c['subgoals']==2 or 0<c['live_steps']<=15000
 assert c['inputs'] and len(c['inputs'])==len(set(c['inputs'])) and pathlib.Path(c['inputs'][-1]).stem==t.rsplit('.H',1)[0]
 for f0 in c['inputs']:
  assert f0 in P and f0.startswith('reductions/')
  if f0 in byfile:assert byfile[f0]['subgoals']==2 and byfile[f0]['group']==c['group']
 for i,f0 in enumerate(c['inputs'][1:]):
  assert pathlib.Path(f0).stem.removesuffix('.R1').rsplit('.H',1)[0]==pathlib.Path(c['inputs'][i]).stem
for f,x in P.items():
 assert not pathlib.PurePosixPath(f).is_absolute() and '..' not in pathlib.PurePosixPath(f).parts
 assert re.fullmatch('[0-9a-f]{40}',x['ref']) and re.fullmatch('[0-9a-f]{64}',x['sha256']) and x['bytes']>0
 assert not pathlib.PurePosixPath(x['path']).is_absolute() and '..' not in pathlib.PurePosixPath(x['path']).parts
 if f in byfile:assert x['ref'] in [p['source_ref'],'ce3ff5203e434a367434d454fb5754b40052d649'] and re.fullmatch('[0-9a-f]{40}',x['git_blob'])
 elif '/' in f:
  assert (x['ref']=='88c9901f4f13422d8c7757fcabe3c54d4f8aae8e' and x['path']=='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'+f) or (x['ref']=='ce3ff5203e434a367434d454fb5754b40052d649' and x['path'].startswith('checkpoints/q7-derived/triplea-free-receiver/h4-heavy/source/') and x['path'].endswith('/'+f) and re.fullmatch('[0-9a-f]{40}',x['git_blob']))
 else:assert x['ref']=='1bad48cf51f521b85ebc401a9e80a0de29611089' and x['path']=='checkpoints/q7-terminal/'+f
keys=G[shard]
for g,ks in p['original_groups'].items():
 assert any(set(ks)<=set(v)for v in G.values())
for i,key in enumerate(keys):
 assert all(f0 not in byfile or next(k for k,v in C.items()if v['file']==f0) in keys[:i] for f0 in C[key]['inputs'])
if mode=='--plan':
 for key in keys:print('Q7_A_PLAN',shard,key,C[key]['sha256'],len(C[key]['inputs']),C[key]['target'])
 print('Q7_A_PLAN_TOTAL',len(C),len(G),len(keys));sys.exit(0)
def fetch(f):
 x=P[f];dest=pkg/f;dest.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path']
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(dest)],check=True)
 b=dest.read_bytes();assert sha(b)==x['sha256'] and len(b)==x['bytes'],f
 if 'git_blob' in x:assert blob(b)==x['git_blob'],f
 return f,b
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
assert tools<=set(P)
needed=tools|{f for key in keys for f in [C[key]['file'],*C[key]['inputs']]}
with concurrent.futures.ThreadPoolExecutor(4) as pool:items=dict(pool.map(fetch,sorted(needed)))
for key in keys:
 c=C[key];t=c['target'];parent,h=t.rsplit('.H',1);body=items[c['file']]
 assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in body
 target=f'OMA.R_{parent.replace(".","_")}.H{h}'.encode()
 if c['subgoals']:
  assert re.search(r'theorem\s+main\s*:\s*H1\s*→\s*H2\s*→\s*'.encode()+re.escape(target)+rb'\s*:=',body)
  assert len(re.findall(rb'^def H[12] : Prop :=',body,re.M))==2
 else:assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(target)+rb'\s*:=',body)
 for i,f in enumerate(c['inputs']):
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in items[f],(key,f)
 print('Q7_A_LINEAGE',key,c['sha256'],*(P[f]['sha256']for f in c['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps({k:C[k]for k in keys},indent=2)+'\n')
hashes={f:P[f]['sha256']for f in needed};hashes['cases.json']=sha((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(hashes.items())))
(pkg.parent/'keys').write_text(''.join(k+'\n'for k in keys))
print('Q7_A_EXACT_STAGE',shard,len(keys),len(needed),'pinned files',flush=True)
PY
if [[ "$mode" == --plan ]]; then exit 0; fi
mapfile -t keys < "$work/keys"
[[ "${#keys[@]}" -gt 0 ]]
if [[ "$mode" == --verify-only ]]; then export VERIFY_ONLY=1; else export VERIFY_ONLY=0; fi
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
# Refuse actual checks outside the approved 12GiB cgroup (no swap).
cgroup=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
[[ -n "$cgroup" && -r "/sys/fs/cgroup$cgroup/memory.max" ]] || { echo "Missing cgroup memory cap"; exit 69; }
cap=$(cat "/sys/fs/cgroup$cgroup/memory.max");swap=$(cat "/sys/fs/cgroup$cgroup/memory.swap.max")
[[ "$cap" =~ ^[0-9]+$ && "$cap" -le 12884901888 && "$swap" = 0 ]] || { echo "Expected <=12GiB and zero swap"; exit 69; }
echo "Q7_A_CGROUP cap=$cap swap=$swap"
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
  git cat-file -e "$OMA_LINT_BASE^{commit}" || { echo 'Pinned OMA commit unavailable after bounded fetch'; exit 68; }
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
  /usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "Q7_A_VERDICT_JSON $1 $(sha256sum "$dest/verdict.json" | cut -d " " -f1)"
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
  sha256sum check.log lint.log verdict.json metrics.txt tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

result=0
for key in "${keys[@]}"; do
  clean_generated || exit 3
  echo "Q7_A_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_A_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_A_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_A_ACCEPTED $key"
  else
    echo "Q7_A_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
