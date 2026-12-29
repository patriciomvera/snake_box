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
url='https://raw.githubusercontent.com/patriciomvera/snake_box/1274f36dfeac779d187094d706ff30c612bfa687/checkpoints/q7-derived/even42422/original-route/spine/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','f54adb3f36c2a3c2384c847e713b884274b6135eda43aa144debc04325bb1e01')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"4242244":["4242244"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert g=='4242244' and list(rows)==[g] and list(cases)==['even4_delivery'+g]
assert rows[g]['status']=='HOLD_ALLOCATION' and rows[g]['children']==[g+x for x in '1234']
assert rows[g]['source']=='84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949'
assert rows[g]['ordered_chain']=='763b213cf44cce828dc5a2008e75e7346694515cad264b516dcbb4bfdb893705'
files={'pins.py','check-leaves.sh','fetch-inputs.py','validate.py','oma-main.txt','oma-objects.txt'}
selected={}
# Physical file audit only. All runtime is excluded.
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
assert __debug__
raw=json.loads(fixed('raw.json','30ab6110a5349a64e8b649fafa3b8e7bba75b70f5186dc92199ad073e464eec3'))
chain=json.loads(fixed('chain.json','21211b9c6e69af19cfb13f325dd9883e1c480ba935e40e73ca732f4cb303f680'))
lint=json.loads(fixed('lint.json',rows[g]['lint']))
assert lint['ok'] and lint['file']==c['file'] and lint['target']=='OMA.R_'+c['target'][:-3].replace('.','_')+c['target'][-3:] and len(lint['hypotheses'])==4
def audit(raw,paths,src,pin):
 import re,hashlib,json
 assert __debug__ and len(paths)==9 and pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
 sha=lambda b:hashlib.sha256(b).hexdigest()
 get=lambda n:json.loads(raw[n])
 result=[];expected={}
 for i,p in enumerate(paths):
  b=src(p);h=sha(b);file=p.replace('parents/','reductions/')
  t=file.split('/')[-1][:-8]
  assert file=='reductions/'+t+'.R1.lean'
  target='OMA.R_'+t[:-3].replace('.','_')+t[-3:]
  th='OMA.R_'+t.replace('.','_')+'_R1.main'
  count=len(re.findall(r'^def H\d+ : Prop',b.decode(),re.M))
  assert 2<=count<=4
  if i==0:
   r=get('c4.status.json');v=get('c4.statement.json');log=raw['c4.check.log']
   assert r['checked_on']==pin and r['sha256']==h and r['verdict']=='accepted'
   assert r['file']==file and r['theorem']==th and r['target']==target and r['hypotheses']==count
   assert 'Client exit 0' in log and 'ACCEPTED: kernel accepted' in log
   evidence='c4.check.log';job=r['job_id'];run=r['workflow']
  elif i==1:
   r=get('rest.receipt.json');v=get('rest.verdict.json');log=v['log'];evidence='rest.verdict.json'
   g=get('rest.guard.json');lin=get('rest.lineage.json')
   assert lin['rev']==r['verified_on']==pin and g['sha256']==lin['sha256']==r['source_sha256']==h
   assert g['parent_sha256']==expected[paths[0]] and r['inputs']==paths[:1]
   assert 'Client exit 0' in raw['rest.check.log'] and log.splitlines()[-1] in raw['rest.check.log']
   job=r['job'];run=r['run']
  else:
   key=['0','4','42','424','4242','42422','424224'][i-2]
   stem='even4_delivery'+key;r=get(stem+'.receipt.json');evidence=stem+'.verdict.json';v=get(evidence);log=v['log']
   assert r['paths']==dict(expected,**{p:h}) and list(r['paths'])==[p]+paths[:i]
   run,job=map(int,re.search('/runs/([0-9]+)/job/([0-9]+)',r['url']).groups())
  if i:
   assert r['verdict_sha256']==sha(raw[evidence].encode())
   assert v['verdict']=='accepted' and 'kernel accepted' in v['reason']
  assert v['ok'] and not v.get('errors') and v['file']==file and v['target']==target and v['theorem']==th and len(v['hypotheses'])==count
  assert 'OMA guard: ok' in log and 'sorryAx' not in log
  ax=re.findall(re.escape("'"+th+"' depends on axioms:")+r'\s*\[([^\]]*)\]',log)
  assert len(ax)==1
  axes=re.split(r',\s*',ax[0].strip())
  assert set(axes)<={'propext','Classical.choice','Quot.sound'}
  if i<2:assert set(axes)==set(r['axioms'])
  expected[p]=h
  result.append(dict(file=p,source=h,target=target,theorem=th,run=run,job=job,guard='ok',axioms=axes,raw=evidence,rawSHA256=sha(raw[evidence].encode())))
 return result
accepted=audit(raw,c['inputs'],lambda p:(out/p).read_bytes(),pin)
assert accepted==[x['evidence'] for x in chain[:9]]
assert chain[9]['source']==c['sha256'] and chain[9]['id']==g and not chain[9]['evidence']
assert set(selected)=={'even4_delivery4242244'}
with (work/'schedule').open('w')as fp:
 for k in groups[g]:
  key='even4_delivery'+k
  print('Q7_LINEAGE',key,rows[k]['source'],*rows[k]['ancestors'])
  print(key,*['even4_delivery'+x for x in rows[k]['children'] if x in groups[g]],file=fp)
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then echo "PLAN_ONLY_OK $shard";exit 0; fi
