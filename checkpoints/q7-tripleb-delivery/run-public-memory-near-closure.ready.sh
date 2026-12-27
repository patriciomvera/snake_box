#!/usr/bin/env bash
# Five approved near-parent closure groups with exact archived memory alternatives. Actual prior receipts mandatory; no submission/dispatch/new SAT.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 1 ]] || exit 64
batch="$1"
case "$batch" in
 tripb_memory_01|tripb_memory_02) count=6;; tripb_memory_03) count=8;; tripb_memory_04) count=7;; tripb_memory_05) count=5;; *) exit 64;;
esac
keys=(); for ((i=1;i<=count;i++)); do printf -v key "%s_%02d" "$batch" "$i"; keys+=("$key"); done
printf 'Q7_PLAN %s %s\n' "$batch" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
work=$(mktemp -d /tmp/q7-tripb-memory.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "Q7_WORK $work"
python3 -I - "$pkg" "$batch" "${VERIFY_ONLY:-0}" "${keys[@]}" <<'PY'
import concurrent.futures,hashlib,json,pathlib,sys,subprocess
pkg=pathlib.Path(sys.argv[1]);batch=sys.argv[2];verify_only=sys.argv[3]=='1';keys=sys.argv[4:]
source_ref='8b6f36022cb94c72b99b5f2dc8bdc34255fb519a'
manifest_sha='52dfb7bd770082888a9ff41ed0f4f6f3b27f9381825bc4f69f9c7b025b97d402'
prefix='checkpoints/q7-tripleb-delivery/'
historical=json.loads(r'''[{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","sha256":"76a6ee0a77c0a235fb67b3a790c12e3b965465c9533787876b93e03bb2d4df89","bytes":6082},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","sha256":"cd645c3ae9cd6e123dd0654a414b51cd7cc2b3ac13048cd5654cc21652a75721","bytes":2636},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","sha256":"244f5d0509fa645f474b62968dab802319cc95286eddeefa76b311edbd37989a","bytes":3196},{"ref":"423048a028ea262e93d67fce1b4c3bdaa82b5d79","path":"checkpoints/q7-terminal/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","sha256":"326d1c134041b4340f82745d7b95d53a0e18fc83e84c1b70960a524e85128892","bytes":3484},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"0162133dd98f9d5f7c18acf3afdb202f24af2689429ae3dab20abb3654cc99e8","bytes":5571},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"8ce9df29ff9fa22fb0dbcb7f599c419a512eef063f5352fbf07d9d53c576adff","bytes":1640}]''')
tools=json.loads(r'''[{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/check-leaves.sh","local":"check-leaves.sh","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","bytes":5416},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/validate.py","local":"validate.py","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","bytes":3451},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/fetch-inputs.py","local":"fetch-inputs.py","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","bytes":1531},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/pins.py","local":"pins.py","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","bytes":649},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-main.txt","local":"oma-main.txt","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","bytes":41},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-objects.txt","local":"oma-objects.txt","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","bytes":2082}]''')
getsha=lambda b:hashlib.sha256(b).hexdigest()
def fetch(ref,p,local,h,sz=None):
 f=pkg/local;f.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+p
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
 data=f.read_bytes()
 assert getsha(data)==h and (sz is None or len(data)==sz),(p,local)
 return f
mf=fetch(source_ref,prefix+'manifest.json','manifest.json',manifest_sha)
m=json.loads(mf.read_bytes());assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and m['lean']=='leanprover/lean4:v4.33.1'
n=dict(m['nodes']);root=m['root'];assert len(n)==1819
alt_ref='d6d32c641755159095535038f0f1c1ff6b7d562c'
alt_sha='5f55d2c28fed5b2029a8be99b51fe3415bc90ed3f13525022527458b62de59ad'
af=fetch(alt_ref,prefix+'memory-alternatives/manifest.json','memory-alternatives.json',alt_sha)
alt=json.loads(af.read_bytes())
assert len(alt['nodes'])==23 and len(alt['original_targets'])==5
for k,x in alt['nodes'].items():
 if k in n:assert k in alt['original_targets'] and n[k]['kind']=='proof' and n[k]['status']=='candidate_static_lint_only' and alt['original_targets'][k]['source_sha256']==n[k]['sha256']
 n[k]=x
def dfs(k):
 x=n[k];p=x['subgoals'];assert p in (0,2,3,4) and x['bytes']<=500000
 assert x['target']==(k+'.R1' if p else k)
 assert x['file']==('reductions/'+k+'.R1.lean' if p else 'proofs/'+k+'.lean')
 out=[k]
 for i in range(1,p+1):out+=dfs(k+'.R1.H'+str(i))
 return out
full=dfs(root);assert len(full)==len(set(full))==1837 and set(full)==set(n)
proposal_ref='884be5cab70266349c3ed4f725912e38e8cb1620'
proposal_sha='5ab65053589311ee1412afc8029ea5d85f917d9eea8c9ee464617aef65b2d7b3'
pf=fetch(proposal_ref,prefix+'memory-near-closure-groups.ready.json','memory-near-closure-groups.ready.json',proposal_sha)
plan=json.loads(pf.read_bytes())
assert plan['source_ref']==source_ref and plan['source_manifest_sha256']==manifest_sha and plan['alternative_ref']==alt_ref and plan['alternative_manifest_sha256']==alt_sha and plan['checker']==m['checker']
batches={b['id']:b for b in plan['batches']};assert len(batches)==5
allkeys=[];prior={}
for b in batches.values():
 z=dfs(b['closure_root']);assert z==b['full_nodes']
 known=b['required_prior_receipts'];ids=[k for k in z if k not in known]
 assert ids==b['nodes'] and len(ids)==b['count'] and set(known)<=set(z)
 assert all(n[k]['sha256']==x.get('original_source_sha256',x['source_sha256']) for k,x in known.items())
 for k,x in known.items():
  if 'original_source_sha256' in x:
   assert x['original_source_sha256']=='c85d50a6fb46fa39e2c1523bba458b18d47722a967b213744c17c34a922e6bbf' and x['source_sha256']=='11427ebf056eafa7c8ae8b9612e16f1eea573b8c4b909f68d8dd94024c68e4ca' and x['repair']['run']==52174711569 and x['repair']['reverse_diff_verified'] and x['repair']['guard']
 assert max(n[k].get('actual_steps',0)for k in ids)==b['max_leaf_steps']<=30000
 assert sum(n[k].get('actual_steps',0)for k in ids)==b['archived_steps']<=160000
 assert max(n[k].get('max_live_slots',0)for k in ids)==b['max_live_slots']<=3209
 assert max(n[k]['bytes']for k in ids)==b['max_source_bytes']<=344184
 allkeys+=ids
 for k,x in known.items():
  if k in prior:assert prior[k]==x
  prior[k]=x
assert len(allkeys)==32 and len(set(allkeys))==32 and len(prior)==16 and set(allkeys).isdisjoint(prior)
todo=batches[batch]['nodes'];assert len(todo)==len(keys)
# During source-only preflight the actual prior results need not exist yet.
# An actual checker run is fail-closed until the immutable accepted-receipt registry is supplied.
prior_ref='3ba67ecedd4925392765bed3113bfb5037d858d8'
prior_sha='ce92aaf57a404fb680b42d85cf1ff3b1d9eac98e3d23d005502c2716aa2a2227'
if not verify_only:
 import re
 assert re.fullmatch(r'[a-f0-9]{40}',prior_ref) and re.fullmatch(r'[a-f0-9]{64}',prior_sha),'Missing actual checked prior receipt pin'
 rf=fetch(prior_ref,prefix+'receipts/prior-accepted-52168691652-52171226198.json','prior-accepted.json',prior_sha)
 accepted=json.loads(rf.read_bytes())
 assert accepted['checker']==m['checker']
 for k,x in batches[batch]['required_prior_receipts'].items():
  y=accepted['accepted'][k];assert y['source_sha256']==x['source_sha256'] and y['target']==x['target'] and y['verdict']=='accepted' and y['guard'] and y['all_raw_receipts_verified']
 print('Q7_REQUIRED_PRIOR_ACCEPTED',batch,len(batches[batch]['required_prior_receipts']),flush=True)
pins={}
def add(entry,local=None):
 local=local or entry['local']
 if local in pins:assert pins[local]==entry
 else:pins[local]=entry
for x in historical+tools:add(x)
def addcandidate(k):
 x=n[k];f=x['file'];ref=alt_ref if k in alt['nodes'] else source_ref;remote=prefix+('memory-alternatives/' if k in alt['nodes'] else '')+f;add({'ref':ref,'path':remote,'local':f,'sha256':x['sha256'],'bytes':x['bytes']})
def chain(k):
 p=k
 z=[]
 while p!=root:
  p=p.rsplit('.R1.H',1)[0]
  assert n[p]['subgoals'] in (2,3,4)
  z.append(p)
 return list(reversed(z))
cases={}
for key,k in zip(keys,todo):
 x=n[k];anc=chain(k)
 for q in anc+[k]:addcandidate(q)
 cases[key]={'target':k,'file':x['file'],'sha256':x['sha256'],'subgoals':x['subgoals'],'inputs':[y['local']for y in historical]+[n[y]['file']for y in anc]}
 print('Q7_LINEAGE',key,x['sha256'],*[pins[f]['sha256']for f in cases[key]['inputs']],flush=True)
def task(x):return fetch(x['ref'],x['path'],x['local'],x['sha256'],x['bytes'])
with concurrent.futures.ThreadPoolExecutor(4)as pool:list(pool.map(task,pins.values()))
(pkg/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
hashes={p:x['sha256']for p,x in pins.items()}
hashes['manifest.json']=manifest_sha;hashes['memory-alternatives.json']=alt_sha;hashes['memory-near-closure-groups.ready.json']=proposal_sha;
if not verify_only:hashes['prior-accepted.json']=prior_sha
hashes['cases.json']=getsha((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+p+'\n'for p,h in sorted(hashes.items())))
print('Q7_EXACT_STAGE',len(pins),'pinned files; exact complete parent closure batch',batch)
PY
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
# Refuse actual checks outside the approved 12GiB cgroup (no swap).
cgroup=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
[[ -n "$cgroup" && -r "/sys/fs/cgroup$cgroup/memory.max" ]] || { echo "Missing cgroup memory cap"; exit 69; }
cap=$(cat "/sys/fs/cgroup$cgroup/memory.max");swap=$(cat "/sys/fs/cgroup$cgroup/memory.swap.max")
[[ "$cap" =~ ^[0-9]+$ && "$cap" -le 12884901888 && "$swap" = 0 ]] || { echo "Expected <=12GiB and zero swap"; exit 69; }
echo "Q7_B_CGROUP cap=$cap swap=$swap"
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
  /usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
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
  sha256sum check.log lint.log verdict.json metrics.txt tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

result=0
for key in "${keys[@]}"; do
  clean_generated || exit 3
  echo "Q7_B_BEGIN $key $(date -u)"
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
 print('Q7_B_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_B_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_B_ACCEPTED $key"
  else
    echo "Q7_B_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
