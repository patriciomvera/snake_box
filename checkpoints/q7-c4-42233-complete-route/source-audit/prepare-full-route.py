#!/usr/bin/env python3
"""Exact source-only 552-node original fallback route; reserved collective pilot never duplicated.
All original sources remain in pinned public Git blobs; only manifests/tools persist locally.
Materialize each selector in temporary scratch, VERIFY_ONLY, then remove exact temporary duplicates.
"""
from pathlib import Path
import json,hashlib,subprocess as sp,os,tempfile,shutil,re
B=Path.cwd();prior=B/'c4-next476-complete-plan/4223244112113';out=B/'c4-42233-full-route';out.mkdir(exist_ok=False)
C=json.load(open('conv/42233/package/cases.json'));R={x['key']:x for x in map(json.loads,open('conv/42233/verified.jsonl'))};byfile={x['file']:x for x in R.values()};pins={p:h for h,p in (x.split() for x in (B/'conv/42233/package/SHA256SUMS').read_text().splitlines())};sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();reserved={'4223341212','42233412121','42233412122'}
assert len(R)==552 and reserved<=set(R)
def src(p):
 f=B/'conv/42233/package'/p
 if f.is_file():b=f.read_bytes()
 else:b=sp.check_output(['git','--git-dir='+str(B/'conv/candidates.git'),'cat-file','blob',byfile[p]['blob']])
 assert sha(b)==pins[p],p
 return b
def build(name,keys,root,join=None):
 d=out/name;d.mkdir();cases={};plan={};files={};blobmap={};used_sources=set()
 def add(p,b,local=True):
  h=sha(b);z=blob(b)
  if p in files:assert files[p]==h and blobmap[p]==z
  else:files[p]=h;blobmap[p]=z
  if local:
   f=d/p;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
 def addsrc(p):
  if p not in files:add(p,src(p),False)
  used_sources.add(p)
 for k in sorted(keys):
  key='odd4_delivery'+k;v=C[key];r=R[k];assert r['lint']=='pass' and v['sha256']==r['sha256'] and v['subgoals']==r['subgoals'];addsrc(v['file']);an=[]
  for p in v['inputs']:addsrc(p);an.append([p,files[p]])
  h=hashlib.sha256(bytes.fromhex(an[0][1])+bytes.fromhex(an[1][1])).digest()
  for p,hh in an[2:]+[[v['file'],v['sha256']]]:h=hashlib.sha256(h+bytes.fromhex(hh)).digest()
  cases[key]=v;plan[key]=dict(source_sha256=v['sha256'],ordered_chain_digest=h.hex(),children=v['subgoals'],target=v['target'],ordered_ancestors=an,old_covered=[k],source_bytes=r['bytes'],resolution_steps=r['resolutions'],static_lint='pass exact pinned original target')
 groups=[]
 if join:
  groups=[dict(batch=join,keys=['odd4_delivery'+root])]
 elif name=='reserved-original-fallback':groups=[dict(batch='fallback-only-if-pilot-not-accepted',keys=sorted(plan))]
 else:
  for i in range(1,R[root]['subgoals']+1):
   kk=sorted(k for k in plan if k.startswith('odd4_delivery'+root+str(i)))
   for j in range(0,len(kk),8):groups.append(dict(batch='child-'+str(i)+'-%02d'%(1+j//8),keys=kk[j:j+8]))
  groups.append(dict(batch='final-root',keys=['odd4_delivery'+root]))
 assert sorted(k for g in groups for k in g['keys'])==sorted(plan)
 for f in ['check-leaves.sh','fetch-inputs.py','oma-main.txt','oma-objects.txt','pins.py','validate.py']:
  b=(B/'conv/42233/package'/f).read_bytes();assert sha(b)==sha((prior/f).read_bytes());add(f,b)
 runner=(prior/'run-local.sh').read_text();i=runner.index('[[ "${keys[*]}" ==');j=runner.index("printf 'Q7_PLAN",i);selector='[[ '+' ||\n   '.join('"${keys[*]}" == "'+' '.join(g['keys'])+'"' for g in groups)+' ]] || exit 64\n';runner=(runner[:i]+selector+runner[j:]).replace('assert group=="42232"','assert group=="42233"');add('run-local.sh',runner.encode())
 add('cases.json',(json.dumps(cases,indent=2)+'\n').encode());add('EXACT-PLAN.json',(json.dumps(dict(source='7d923865ba31ab4b2c13bf9c09027958fac3e0a2',checker='26b4f6bc54ca49aa93a9f51111849daac01d9519',root=root,exact_cases=len(plan),covered_old=len(keys),cases=plan,groups=groups,status='DORMANT exact original fallback route; reserved collective scope separate'),indent=2)+'\n').encode())
 text=''.join(h+'  '+p+'\n'for p,h in sorted(files.items()));sums=sha(text.encode());add('SHA256SUMS',text.encode());add('SHA256SUMS.sha256',(sums+'  SHA256SUMS\n').encode())
 # Actual selector dry, no persistent duplicate original source, and clean only our own temporary dry paths.
 for g in groups:
  with tempfile.TemporaryDirectory(prefix='c4-42233-route-dry-')as tt:
   p=Path(tt)
   for f in d.iterdir():
    if f.is_file():shutil.copyfile(f,p/f.name)
   wanted={f for k in g['keys']for f in [cases[k]['file'],*cases[k]['inputs']]}
   for f in wanted:
    b=src(f);assert sha(b)==files[f];t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
   r=sp.run(['bash',str(p/'run-local.sh'),'42233',*g['keys']],env=dict(os.environ,Q7_LOCAL_PACKAGE=str(p),VERIFY_ONLY='1'),capture_output=True,text=True)
   if r.returncode:raise RuntimeError(g,r.stdout[-400:],r.stderr[-400:])
   work=re.search(r'^HF WORK (/tmp/q7-odd422\.[A-Za-z0-9]+)$',r.stdout,re.M);assert work
   wp=Path(work[1]);assert wp.is_dir() and wp.stat().st_uid==os.getuid();shutil.rmtree(wp)
 (d/'LOCAL-BLOB-MAP.json').write_text(json.dumps(blobmap,sort_keys=True)+'\n')
 print(name,len(plan),len(groups),'dry passed',flush=True)
 return dict(package=name,root=root,old_nodes=len(keys),actual_gates=len(keys),groups=len(groups),max_group=max(len(g['keys'])for g in groups),sha256sums=sums,runner_sha256=files['run-local.sh'],exact_plan_sha256=files['EXACT-PLAN.json'],source_blob_count=len(used_sources),file_count=len(blobmap),gated=[g['batch']for g in groups if g['batch'] in ('final-root','join-42233','fallback-only-if-pilot-not-accepted')])
m=[]
for root in ['422331','422332','422333','422334']:m.append(build(root,[k for k in R if k.startswith(root)and k not in reserved],root))
m.append(build('reserved-original-fallback',list(reserved),'4223341212'));m.append(build('outer-join42233',['42233'],'42233','join-42233'))
assert sum(x['old_nodes']for x in m)==552
(out/'MASTER-PLAN.json').write_text(json.dumps(dict(status='DORMANT SOURCE ONLY; no dispatch',root='42233',original_required=552,source_ref='7d923865ba31ab4b2c13bf9c09027958fac3e0a2',pilot= {'root':'4223341212','run':52304884974,'source_ref':'729fdbc0c9a91fb7fa80b8d4c3da54bc94f074b9','reserved_old':sorted(reserved),'fallback':'Never dispatch original trio while pilot active or if actual accepted'},primary_original_gates=549,pilot_accept_actual_total=550,pilot_reject_actual_total=552,packages=m),indent=2)+'\n')
