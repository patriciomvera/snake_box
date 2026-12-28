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
import concurrent.futures,hashlib,json,pathlib,sys,subprocess,re
plan=pathlib.Path(sys.argv[1]);expected=sys.argv[2];mode=sys.argv[3];shard=sys.argv[4];pkg=pathlib.Path(sys.argv[5]) if sys.argv[5] else None
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
data=plan.read_bytes();assert sha(data)==expected
p=json.loads(data);assert p['schema']=='q7-triplea-activation-v1' and p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert p['lean']=='leanprover/lean4:v4.33.1' and p['fc']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert all(re.fullmatch('[0-9a-f]{40}',p[x]) for x in ['source_ref','claims_ref'])
assert all(re.fullmatch('[0-9a-f]{64}',p[x]) for x in ['source_manifest_sha256','source_sha_manifest_sha256','claims_sha256','source_audit_sha256'])
assert p['prefix']=='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'
C=p['cases'];G=p['shards'];P=p['pins'];flat=sum(G.values(),[]);assert 1<=len(G)<=20 and len(flat)==len(set(flat))==len(C) and set(flat)==set(C)
assert all(re.fullmatch(r'shard_\d{2}',k) and bool(v) for k,v in G.items())
targets=[x['target']for x in C.values()];assert len(targets)==len(set(targets))
excluded=set(p['excluded_accepted'])|set(p['excluded_reserved']);assert not excluded.intersection(targets)
for key,c in C.items():
 assert re.fullmatch(r'tripa_\d+',key) and c['target'].startswith(p['root']+'.R1.H') and c['subgoals']==0
 assert c['file']=='proofs/'+c['target']+'.lean' and c['sha256']==P[c['file']]['sha256'] and P[c['file']]['bytes']<=524288
 assert c['inputs'] and len(c['inputs'])==len(set(c['inputs'])) and pathlib.Path(c['inputs'][-1]).stem==c['target'].rsplit('.H',1)[0]
 assert all(f in P and f.startswith('reductions/') for f in c['inputs'])
for local,x in P.items():
 assert not pathlib.PurePosixPath(local).is_absolute() and '..' not in pathlib.PurePosixPath(local).parts
 assert re.fullmatch('[0-9a-f]{40}',x['ref']) and re.fullmatch('[0-9a-f]{64}',x['sha256']) and x['bytes']>0
 assert not pathlib.PurePosixPath(x['path']).is_absolute() and '..' not in pathlib.PurePosixPath(x['path']).parts
 if '/' in local:
  assert x['ref']==p['source_ref'] and x['path']==p['prefix']+('leaves/'+pathlib.Path(local).name if local.startswith('proofs/') else local)
 else:assert x['ref']=='1bad48cf51f521b85ebc401a9e80a0de29611089' and x['path']=='checkpoints/q7-terminal/'+local
if mode=='--plan':
 M={'layer_0': ['tripa_0023', 'tripa_0102', 'tripa_0020', 'tripa_0182', 'tripa_0009', 'tripa_0108'], 'layer_1': ['tripa_0019', 'tripa_0006', 'tripa_0190', 'tripa_0148', 'tripa_0135']};assert shard in M;keys=M[shard]
 for key in keys:print('Q7_A_PLAN',shard,key,C[key]['sha256'],len(C[key]['inputs']),C[key]['target'])
 print('Q7_A_PLAN_TOTAL',len(C),len(G),len(keys))
 sys.exit(0)
M={'layer_0': ['tripa_0023', 'tripa_0102', 'tripa_0020', 'tripa_0182', 'tripa_0009', 'tripa_0108'], 'layer_1': ['tripa_0019', 'tripa_0006', 'tripa_0190', 'tripa_0148', 'tripa_0135']};assert shard in M; keys=M[shard]
def fetch(ref,path,local,h,size=None,gitblob=None):
 f=pkg/local;f.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
 b=f.read_bytes();assert sha(b)==h and (size is None or len(b)==size) and (gitblob is None or blob(b)==gitblob),(path,local);return b
# Independent immutable metadata checks, including exact live/local exclusions pinned at activation.
manifest=json.loads(fetch(p['source_ref'],p['prefix']+'manifest.json','source-manifest.json',p['source_manifest_sha256']))
sums=fetch(p['source_ref'],p['prefix']+'SHA256SUMS','source-SHA256SUMS',p['source_sha_manifest_sha256'])
claims=json.loads(fetch(p['claims_ref'],p['prefix']+'LOCAL_CLAIMS.json','source-claims.json',p['claims_sha256']))
assert set(claims['accepted'])==set(p['excluded_accepted']) and {x['target']for x in claims['local_active_or_reserved']}==set(p['excluded_reserved'])
assert set(manifest['leaves'])-excluded==set(targets)
mf={f.removeprefix('./'):h for h,f in (l.split() for l in sums.decode().splitlines())}
for key,c in C.items():
 t=c['target'];x=manifest['leaves'][t];assert x['sha256']==c['sha256'] and x['bytes']==P[c['file']]['bytes'] and 'leaves/'+t+'.lean' in mf and mf['leaves/'+t+'.lean']==c['sha256']
 # exact ordered ancestry from published reductions: six base followed by each R1 prefix.
 parts=t.split('.');derived=[]
 for i in range(1,len(parts)):
  if parts[i-1]=='R1':
   f='reductions/'+'.'.join(parts[:i])+'.lean'
   if f in mf:derived.append(f)
 assert derived==c['inputs'],key
 for f in derived:assert mf[f]==P[f]['sha256'],f
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
assert tools<=set(P)
needed=tools|{f for key in keys for f in [C[key]['file'],*C[key]['inputs']]}
def task(f):
 x=P[f];return f,fetch(x['ref'],x['path'],f,x['sha256'],x['bytes'],x.get('git_blob'))
with concurrent.futures.ThreadPoolExecutor(4) as pool:items=dict(pool.map(task,sorted(needed)))
for key in keys:
 c=C[key];t=c['target'];parent,h=t.rsplit('.H',1);body=items[c['file']]
 assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in body
 assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(f'OMA.R_{parent.replace(".","_")}.H{h}'.encode())+rb'\s*:=',body),t
 for i,f in enumerate(c['inputs']):
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in items[f],(key,f)
 # Exact failed-only correction from the accepted TripleB layer proof normalization.
 K={'tripa_0006': {'original_sha256': 'a81b36beb07c6fa6bacbbfd0b62e72959ad1ab5845bd629b0d7f830dd43c16d4', 'corrected_sha256': 'e1bbcc06353108f90a55986a5079ae520fd8760064c9067af0a23ff216865daa', 'bytes': 321862, 'rewrites': 12}, 'tripa_0009': {'original_sha256': 'd228a5080dbbb85dbdf6751de4038bd6b69109710c18d400e12cc69eecfbc81d', 'corrected_sha256': 'c566408699026e461f41b8bc2773a1d83e8b6062092693e8207b4b0617fb085f', 'bytes': 354111, 'rewrites': 9}, 'tripa_0019': {'original_sha256': 'fa3813cff4ce300d7fddd69f305bb055acbca0d8698a1c714e072aa1bf9e24b0', 'corrected_sha256': '195db58441fb9b8503f3fc4a2f88e9579966f12bc689c070f1a6e337fa7396fa', 'bytes': 281490, 'rewrites': 9}, 'tripa_0020': {'original_sha256': '4b95f5c15be6ef37e59655eb32b9f51557a9aabd436dab3c40fd2b68efb471d8', 'corrected_sha256': '71e4dff82e8cf97e2eef6d4b0b08c22d2c1b718d67811aad01e2eae7b5c3a3d1', 'bytes': 316417, 'rewrites': 8}, 'tripa_0023': {'original_sha256': '7a930a47d3c64d93b2deb8d11fb91257dd515cd2cb7979289e7a894aab6e07be', 'corrected_sha256': '02da7f79360f2cb0d38d02e510295023de39ccdf6fad377aa49af067a9ac4d52', 'bytes': 282805, 'rewrites': 9}, 'tripa_0102': {'original_sha256': 'ca7a888e2de2da9df40349b832b89ebdeb55b9ce58401d3d405e1876903706e4', 'corrected_sha256': '13c6ccbbf3d320563e51c099cb4494a66253001d273a252220f2dab044135bad', 'bytes': 283927, 'rewrites': 8}, 'tripa_0108': {'original_sha256': 'ff04dc60d96b946ff5727bb6889aac666e29a71e85cee62b95467b2e56bd8bfc', 'corrected_sha256': '462117850715ab307441bd226473bffa36e4b78a0f92938c075dc108ceeaed11', 'bytes': 399107, 'rewrites': 9}, 'tripa_0135': {'original_sha256': '15cf68c7fc3fda9b18d021ea303606a4d1c1163342f03f24a5e3bb97b361bc53', 'corrected_sha256': '47c41ba2fa33b12845ba71e3565d9fca5eb6143fd7c9c0329566872df2911c0f', 'bytes': 371535, 'rewrites': 8}, 'tripa_0148': {'original_sha256': '5452221cf687ce5df0a6d74d651d791b9af0516bce8d79c1b9ad2ca620395c51', 'corrected_sha256': 'dd61d926be152f361318c993f0948a9453d920f2e47ef7d2069ca2a0a05054d7', 'bytes': 368433, 'rewrites': 8}, 'tripa_0182': {'original_sha256': 'addc25197a914fbdd7a4e0a252028ea301c8ef86e4895385e4874c2268078358', 'corrected_sha256': 'b4da08906bab0969af53072f56e7ccac84612c419594416e70a1117103ad4980', 'bytes': 333162, 'rewrites': 9}, 'tripa_0190': {'original_sha256': '184ccea96d444c26a22bb3719b3c31023e4f445b806e3efdc4c1b11f23a4a490', 'corrected_sha256': '88eb2fa9bf9ffe74e3ed7bc0342d648a8fb98ab587f25ae6dfbde565dc13d576', 'bytes': 342628, 'rewrites': 8}}; assert key in K and c['sha256']==K[key]['original_sha256']
 old='by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]'
 head='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
 scope='set_option maxHeartbeats 4000000 in\n'
 src=body.decode();replacements=[]
 def fix(m):
  block=m[0]
  if old not in block:return block
  n=re.search(r'\(s := ([01])\)',block);assert n
  side=int(n[1]);pred=next(x for x in block.splitlines()if 'have hpred' in x)
  assert ('≠' in pred)==(side==1)
  new=("by\n        have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he" if side==0 else "by\n        have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne")
  assert block.count(old)==1;replacements.append(new)
  return block.replace(old,new,1)
 corrected=re.sub(r'^  · change[\s\S]*?(?=^  · change|\Z)',fix,src,flags=re.M)
 assert len(replacements)==K[key]['rewrites'] and old not in corrected and src.count(head)==1
 assert scope+head not in corrected;corrected=corrected.replace(head,scope+head,1)
 rev=corrected.replace(scope+head,head,1)
 for x in set(replacements):rev=rev.replace(x,old)
 assert rev==src
 b=corrected.encode();assert len(b)==K[key]['bytes'] and sha(b)==K[key]['corrected_sha256']
 (pkg/c['file']).write_bytes(b);c['sha256']=sha(b);P[c['file']]['sha256']=sha(b)
 print('Q7_A_LINEAGE',key,c['sha256'],*(P[f]['sha256']for f in c['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps({k:C[k]for k in keys},indent=2)+'\n')
hashes={f:P[f]['sha256']for f in needed};hashes.update({'source-manifest.json':p['source_manifest_sha256'],'source-SHA256SUMS':p['source_sha_manifest_sha256'],'source-claims.json':p['claims_sha256'],'cases.json':sha((pkg/'cases.json').read_bytes())})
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
