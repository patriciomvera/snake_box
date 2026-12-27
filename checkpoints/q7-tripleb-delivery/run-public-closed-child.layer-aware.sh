#!/usr/bin/env bash
# Dormant whole first major TripleB child: actual 24 prior accepted receipts mandatory, 25 new checks, no solver.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 1 ]] || exit 64
batch="$1"
case "$batch" in
 tripb_major_01) count=5;; tripb_major_02|tripb_major_03) count=10;; *) exit 64;;
esac
keys=(); for ((i=1;i<=count;i++)); do printf -v key "%s_%02d" "$batch" "$i"; keys+=("$key"); done
printf 'Q7_PLAN %s %s\n' "$batch" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
work=$(mktemp -d /tmp/q7-tripb-major.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "Q7_WORK $work"
python3 -I - "$pkg" "$batch" "${VERIFY_ONLY:-0}" "${keys[@]}" <<'PY'
import concurrent.futures,hashlib,json,pathlib,sys,subprocess,re
pkg=pathlib.Path(sys.argv[1]);batch=sys.argv[2];verify_only=sys.argv[3]=='1';keys=sys.argv[4:]
prefix='checkpoints/q7-tripleb-delivery/'
source_ref='8b6f36022cb94c72b99b5f2dc8bdc34255fb519a'
prior_alt_ref='d6d32c641755159095535038f0f1c1ff6b7d562c'
major_alt_ref='4556e057fcef4acd590c52e453acc45f377e7f72'
plan_ref='3aa7e0dcc1b911ba17b625ac0663f711f19b249e'
historical=json.loads(r'''[{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","sha256":"76a6ee0a77c0a235fb67b3a790c12e3b965465c9533787876b93e03bb2d4df89","bytes":6082},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","sha256":"cd645c3ae9cd6e123dd0654a414b51cd7cc2b3ac13048cd5654cc21652a75721","bytes":2636},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","sha256":"244f5d0509fa645f474b62968dab802319cc95286eddeefa76b311edbd37989a","bytes":3196},{"ref":"423048a028ea262e93d67fce1b4c3bdaa82b5d79","path":"checkpoints/q7-terminal/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","sha256":"326d1c134041b4340f82745d7b95d53a0e18fc83e84c1b70960a524e85128892","bytes":3484},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"0162133dd98f9d5f7c18acf3afdb202f24af2689429ae3dab20abb3654cc99e8","bytes":5571},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"8ce9df29ff9fa22fb0dbcb7f599c419a512eef063f5352fbf07d9d53c576adff","bytes":1640}]''')
tools=json.loads(r'''[{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/check-leaves.sh","local":"check-leaves.sh","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","bytes":5416},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/validate.py","local":"validate.py","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","bytes":3451},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/fetch-inputs.py","local":"fetch-inputs.py","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","bytes":1531},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/pins.py","local":"pins.py","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","bytes":649},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-main.txt","local":"oma-main.txt","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","bytes":41},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-objects.txt","local":"oma-objects.txt","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","bytes":2082}]''')
groups=json.loads(r'''{"tripb_major_01":["SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2"],"tripb_major_02":["SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2"],"tripb_major_03":["SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1","SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2"]}''')
getsha=lambda b:hashlib.sha256(b).hexdigest()
def fetch(ref,path,local,h,sz=None):
 f=pkg/local;f.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
 b=f.read_bytes();assert getsha(b)==h and (sz is None or len(b)==sz),(path,local);return f
base_sha='52dfb7bd770082888a9ff41ed0f4f6f3b27f9381825bc4f69f9c7b025b97d402'
prior_alt_sha='5f55d2c28fed5b2029a8be99b51fe3415bc90ed3f13525022527458b62de59ad'
major_sha='94eb21f0555ed6c73f00e1056b1057e03b04ffcacab018be552f05081be906ce'
plan_sha='70c4d69f03580558e54a1c94e16540afa4f3aa5bc8d2319828c0e8f4d4a5f7b1'
m=json.loads(fetch(source_ref,prefix+'manifest.json','manifest.json',base_sha).read_bytes())
a=json.loads(fetch(prior_alt_ref,prefix+'memory-alternatives/manifest.json','prior-alt.json',prior_alt_sha).read_bytes())
b=json.loads(fetch(major_alt_ref,prefix+'major-first-child-alternatives/manifest.json','major-alt.json',major_sha).read_bytes())
p=json.loads(fetch(plan_ref,prefix+'major-first-child-alternatives/whole-child-plan.layer-aware.json','whole-child-plan.json',plan_sha).read_bytes())
assert m['checker']==p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
variant_ref='a41ef71b1b4c7a3e7404ee63f56edc95d1d483cc'
variant_sha='056818d1ac2e706e3595cb4250fcd3fc6d89ac6d4a8d94e0c7d4ad988cab48fe'
v=json.loads(fetch(variant_ref,prefix+'major-first-child-layer-aware/manifest.json','heartbeat-variants.json',variant_sha).read_bytes())
assert len(v['nodes'])==11 and all(k in b['nodes'] and x['original_sha256']==b['nodes'][k]['sha256'] and x['reverse_diff_verified'] and x['static_lint_ok'] and x['kind']=='proof' for k,x in v['nodes'].items())
n={**m['nodes'],**a['nodes'],**b['nodes'],**v['nodes']}
def dfs(k):
 return [k]+[z for i in range(1,n[k]['subgoals']+1) for z in dfs(k+'.R1.H'+str(i))]
full=dfs(p['root'])
assert full==p['complete_exact_nodes'] and len(full)==len(set(full))==49
prior={**p['actual_prior_receipts'],**p['active_siblings']}
todo=p['new_candidates']
assert len(prior)==24 and len(todo)==25 and set(prior).isdisjoint(todo) and set(prior)|set(todo)==set(full)
assert set().union(*(set(v)for v in groups.values()))==set(todo) and sum(map(len,groups.values()))==25
assert all(n[k]['sha256']==x['sha256'] and n[k]['file']==x['file'] and n[k]['subgoals']==x['subgoals'] for k,x in todo.items())
assert all(x.get('actual_steps',0)<=27457 and x['bytes']<=333887 and x.get('max_live_slots',0)<=3016 for x in todo.values())
registry_ref='855122914762c31c1225a7450d8bf23f8936d7e1'
registry_sha='f9bbabe13de4b2d8777710f7643fe99c507ba9da2735cea85bf3fb09b25edd51'
if not verify_only:
 assert re.fullmatch(r'[a-f0-9]{40}',registry_ref) and re.fullmatch(r'[a-f0-9]{64}',registry_sha),'Missing actual 24 prior accepted registry'
 reg=json.loads(fetch(registry_ref,prefix+'major-first-child-alternatives/prior-accepted.json','prior-accepted.json',registry_sha).read_bytes())
 assert reg['checker']==p['checker'] and len(reg['accepted'])==24
 for k,x in prior.items():
  y=reg['accepted'][k];assert y['source_sha256']==x.get('actual_source_sha',x.get('expected_source_sha')) and y['target']==x['target'] and y['verdict']=='accepted' and y['guard'] and y['all_raw_receipts_verified']
 print('Q7_REQUIRED_PRIOR_ACCEPTED',batch,24,flush=True)
pins={}
def add(x):
 if x['local'] in pins:assert pins[x['local']]==x
 else:pins[x['local']]=x
for x in historical+tools:add(x)
def addcandidate(k):
 x=n[k];f=x['file']
 if k in v['nodes']:ref=variant_ref;remote=prefix+'major-first-child-layer-aware/'+f
 elif k in b['nodes']:ref=major_alt_ref;remote=prefix+'major-first-child-alternatives/'+f
 elif k in a['nodes']:ref=prior_alt_ref;remote=prefix+'memory-alternatives/'+f
 else:ref=source_ref;remote=prefix+f
 add(dict(ref=ref,path=remote,local=f,sha256=x['sha256'],bytes=x['bytes']))
def chain(k):
 z=[]
 while k!=m['root']:
  k=k.rsplit('.R1.H',1)[0]
  assert n[k]['subgoals'] in (2,3,4);z.append(k)
 return list(reversed(z))
cases={}
assert len(groups[batch])==len(keys)
for key,k in zip(keys,groups[batch]):
 x=n[k];ch=chain(k)
 for h in ch:addcandidate(h)
 addcandidate(k)
 cases[key]=dict(target=k,file=x['file'],sha256=x['sha256'],subgoals=x['subgoals'],inputs=[x['local']for x in historical]+[n[h]['file']for h in ch])
with concurrent.futures.ThreadPoolExecutor(4)as pool:list(pool.map(lambda x:fetch(x['ref'],x['path'],x['local'],x['sha256'],x['bytes']),pins.values()))
oldterm='by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]'
newterm='by\n        have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne'
layer0term="by\n        have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he"
head='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
for k in groups[batch]:
 if k in v['nodes']:
  x=v['nodes'][k];ss=(pkg/x['file']).read_text('utf8')
  assert ss.count(newterm)==x['layer1_unchanged'] and ss.count(layer0term)==x['layer0_fixed']
  assert x['layer0_fixed']+x['layer1_unchanged']==x['physical_peel_replacements']
  assert getsha(ss.replace(layer0term,newterm).encode('utf8'))==x['previous_variant_sha256']
  ss=ss.replace('set_option maxHeartbeats 4000000 in\n'+head,head,1).replace(newterm,oldterm).replace(layer0term,oldterm)
  assert getsha(ss.encode('utf8'))==x['original_sha256']
for key,x in cases.items():print('Q7_LINEAGE',key,x['sha256'],*(pins[f]['sha256']for f in x['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
hashes={k:x['sha256']for k,x in pins.items()};hashes.update({'manifest.json':base_sha,'prior-alt.json':prior_alt_sha,'major-alt.json':major_sha,'whole-child-plan.json':plan_sha,'heartbeat-variants.json':variant_sha,'cases.json':getsha((pkg/'cases.json').read_bytes())})
if not verify_only:hashes['prior-accepted.json']=registry_sha
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+k+'\n'for k,h in sorted(hashes.items())))
print('Q7_EXACT_STAGE',batch,len(cases),len(pins),'pinned exact complete major child subset',flush=True)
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
