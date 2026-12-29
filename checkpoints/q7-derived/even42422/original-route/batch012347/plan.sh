#!/usr/bin/env bash
# Only public pinned C4 even 012347 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset HF_API_TOKEN HF_HUB_TOKEN GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ ${PLAN_ONLY:-0} == 1 ]] || exit 64
export VERIFY_ONLY=1
shard=$1
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$pkg" "$run"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import subprocess,sys,hashlib,json,os,shutil,concurrent.futures
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/4304cc8acea1921f8e7c57d82112d6cfdaed6472/checkpoints/q7-derived/even42422/original-route/batch012347/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','c2d7e647b0afd66bce13be606c03a6533090fc913ecb1b0fa670a707d1cb9cc8')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"donor012347":["424224423111112","42422442311112123","42422442311112132","4242244231112212","424224423111231","424224423111244","4242244231113321","424224423111441","424224423112142","4242244231132114","42422442311321441","42422442311322222","4242244231133312","42422442311422222","42422442311423111","4242244231142331","424224423114411","42422442311442","424224423122322","42422442312321131","424224423123212","4242244231314313","424224423132212","424224423133242","424224423133421","424224423143124","4242244231433131"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==27 and [len(x) for x in groups.values()]==[27]
assert len(set(sum(groups.values(),[])))==27
for root,ids in groups.items():
 assert sorted(ids)==sorted(rows) and all(not rows[k]['children'] and k.startswith('4242244231') for k in ids)
 assert not any(k.startswith(j) for k in ids for j in ids if j!=k)
rows={k:rows[k] for k in sum(groups.values(),[])}
assert g in groups and 1<=len(groups[g])<=36
files={'pins.py','check-leaves.sh','fetch-inputs.py','validate.py','oma-main.txt','oma-objects.txt'}
selected={}
for group,keys in groups.items():
 done=set() if group!='join' else set(rows)-set(keys)
 for k in keys:
  assert all(c in done for c in rows[k]['children'])
  done.add(k)
for k in groups[g]:
 key='even4_delivery'+k;c=cases[key];v=rows[k]
 assert c['file']==v['file'] and c['sha256']==v['source']==pins[c['file']] and c['target']==v['target']
 assert [pins[p] for p in c['inputs']]==v['ancestors']
 a=v['ancestors'];h=a[0]
 for u in a[1:]+[v['source']]:h=sha(bytes.fromhex(h+u))
 assert h==v['ordered_chain']
 assert v['children']==[k+str(i+1)for i in range(c['subgoals'])]
 files.update(c['inputs']+[c['file']]);selected[key]=c
def fetch(f):
 p=out/f;p.parent.mkdir(exist_ok=True);p.write_bytes(fixed('kit/'+f,pins[f]))
with concurrent.futures.ThreadPoolExecutor(7)as pool:list(pool.map(fetch,sorted(files)))
(out/'cases.json').write_text(json.dumps(selected,sort_keys=True,separators=(',',':'))+'\n')
files.add('cases.json')
(out/'SHA256SUMS').write_text(''.join(sha((out/f).read_bytes())+'  '+f+'\n'for f in sorted(files)))
with (work/'schedule').open('w')as fp:
 for k in groups[g]:
  key='even4_delivery'+k
  print('Q7_LINEAGE',key,rows[k]['source'],*rows[k]['ancestors'])
  print(key,*['even4_delivery'+x for x in rows[k]['children'] if x in groups[g]],file=fp)
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then echo "PLAN_ONLY_OK $shard";exit 0; fi
