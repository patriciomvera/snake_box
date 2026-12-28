#!/usr/bin/env python3
"""Exact source-only full 422124 route, five substantive conditional candidates plus original fallback.
No persistent duplicate proof source; materialize only exact group selector and remove own temporary copy.
"""
from pathlib import Path
import json,hashlib,subprocess as sp,os,tempfile,shutil,re
B=Path.cwd();orig=B/'group124/segmented';q=B/'c4-422124-collective-source-audit';prior=B/'c4-next476-complete-plan/4223244112113';out=B/'c4-422124-full-route';out.mkdir(exist_ok=False)
C=json.load(open(orig/'cases.json'));R=json.load(open(orig/'manifest.json'));pins={p:h for h,p in (x.split() for x in (orig/'SHA256SUMS').read_text().splitlines())};sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();lintpins={k:h for k,h,v in (l.split()for l in open('lint124.log')if l.strip()) if v=='lint=pass'};assert len(R)==len(C)==len(lintpins)==558
dirs=['collective-4221244421111111211/v2','collective-dualbank-422124441112211','collective-dualbank-42212432111121112','collective-dualbank-422124211112111112','collective-dualbank-4221241311111111212']
alts={}
for d in dirs:
 a=json.load(open(q/d/'AUDIT.json'));k=a['old_covered'][0];f=q/d/'proofs'/(a['target']+'.lean');assert sha(f.read_bytes())==a['source_sha256'] and a['static_lint'] and a['source_bytes']<=524288 and a['unique_ops']<=30000 and a['old_covered']==[k,k+'1',k+'2'];alts[k]=(a,f)
omitted={x for a,f in alts.values()for x in a['old_covered'][1:]};assert len(omitted)==10
newpaths={'proofs/'+a['target']+'.lean':f for a,f in alts.values()}
def src(p,use_new=True):
 if use_new and p in newpaths:b=newpaths[p].read_bytes();assert sha(b)==next(a['source_sha256']for a,f in alts.values()if f==newpaths[p]);return b
 b=(orig/p).read_bytes();assert sha(b)==pins[p],p;return b
def build(name,keys,root,mode='primary'):
 d=out/name;d.mkdir();cases={};plan={};files={};blobmap={};used_sources=set()
 def add(p,b,local=True):
  h=sha(b);z=blob(b)
  if p in files:assert files[p]==h and blobmap[p]==z
  else:files[p]=h;blobmap[p]=z
  if local:
   f=d/p;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
 def source(p):
  if p not in files:add(p,src(p,mode!='fallback'),False)
  used_sources.add(p)
 for k in sorted(keys):
  key='odd4_delivery'+k;v=dict(C[key]);r=R[k];assert v['sha256']==r['sha256']==lintpins[k]
  if mode=='primary' and k in alts:
   a,f=alts[k];v.update(file='proofs/'+a['target']+'.lean',sha256=a['source_sha256'],subgoals=0);old=a['old_covered'];ops=a['unique_ops'];lint=a['static_lint']
  else:old=[k];ops=r['resolutions'];lint='pass exact prior pinned original target'
  source(v['file']);assert files[v['file']]==v['sha256'];an=[]
  for p in v['inputs']:source(p);an.append([p,files[p]])
  h=hashlib.sha256(bytes.fromhex(an[0][1])+bytes.fromhex(an[1][1])).digest()
  for p,hh in an[2:]+[[v['file'],v['sha256']]]:h=hashlib.sha256(h+bytes.fromhex(hh)).digest()
  if mode=='primary' and k in alts:assert an==a['ordered_ancestors'] and h.hex()==a['ordered_chain_digest']
  cases[key]=v;plan[key]=dict(source_sha256=v['sha256'],ordered_chain_digest=h.hex(),children=v['subgoals'],target=v['target'],ordered_ancestors=an,old_covered=old,source_bytes=len(src(v['file'],mode!='fallback')),resolution_steps=ops,static_lint=lint)
 groups=[]
 if mode=='join':groups=[dict(batch='join-422124',keys=['odd4_delivery'+root])]
 elif mode=='fallback':
  for k in sorted(alts):groups.append(dict(batch='fallback-'+k,keys=['odd4_delivery'+z for z in alts[k][0]['old_covered']]))
 else:
  for i in range(1,C['odd4_delivery'+root]['subgoals']+1):
   kk=sorted(k for k in plan if k.startswith('odd4_delivery'+root+str(i)))
   for j in range(0,len(kk),8):groups.append(dict(batch='child-'+str(i)+'-%02d'%(1+j//8),keys=kk[j:j+8]))
  groups.append(dict(batch='final-root',keys=['odd4_delivery'+root]))
  for k,v in plan.items():assert [z for z in plan if z[:-1]==k]==[k+str(j) for j in range(1,v['children']+1)]
 assert sorted(k for g in groups for k in g['keys'])==sorted(plan)
 for f in ['check-leaves.sh','fetch-inputs.py','oma-main.txt','oma-objects.txt','pins.py','validate.py']:
  b=(orig/f).read_bytes();assert sha(b)==sha((prior/f).read_bytes());add(f,b)
 runner=(prior/'run-local.sh').read_text();i=runner.index('[[ "${keys[*]}" ==');j=runner.index("printf 'Q7_PLAN",i);selector='[[ '+' ||\n   '.join('"${keys[*]}" == "'+' '.join(g['keys'])+'"' for g in groups)+' ]] || exit 64\n';runner=(runner[:i]+selector+runner[j:]).replace('42213|42222','422124|42213|42222').replace('assert group=="42232"','assert group=="422124"');add('run-local.sh',runner.encode())
 add('cases.json',(json.dumps(cases,indent=2)+'\n').encode());oldcount=sum(len(v['old_covered'])for v in plan.values());add('EXACT-PLAN.json',(json.dumps(dict(source='7d923865ba31ab4b2c13bf9c09027958fac3e0a2',checker='26b4f6bc54ca49aa93a9f51111849daac01d9519',root=root,exact_cases=len(plan),covered_old=oldcount,cases=plan,groups=groups,status='DORMANT source-only; static alternative not accepted; original fallback isolated'),indent=2)+'\n').encode())
 text=''.join(h+'  '+p+'\n'for p,h in sorted(files.items()));sums=sha(text.encode());add('SHA256SUMS',text.encode());add('SHA256SUMS.sha256',(sums+'  SHA256SUMS\n').encode())
 for g in groups:
  with tempfile.TemporaryDirectory(prefix='c4-422124-route-dry-')as tt:
   p=Path(tt)
   for f in d.iterdir():
    if f.is_file():shutil.copyfile(f,p/f.name)
   wanted={f for k in g['keys']for f in [cases[k]['file'],*cases[k]['inputs']]}
   for f in wanted:
    b=src(f,mode!='fallback');assert sha(b)==files[f];t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
   r=sp.run(['bash',str(p/'run-local.sh'),'422124',*g['keys']],env=dict(os.environ,Q7_LOCAL_PACKAGE=str(p),VERIFY_ONLY='1'),capture_output=True,text=True)
   if r.returncode:raise RuntimeError(g,r.stdout[-400:],r.stderr[-400:])
   work=re.search(r'^HF WORK (/tmp/q7-odd422\.[A-Za-z0-9]+)$',r.stdout,re.M);assert work
   wp=Path(work[1]);assert wp.is_dir() and wp.stat().st_uid==os.getuid();shutil.rmtree(wp)
 (d/'LOCAL-BLOB-MAP.json').write_text(json.dumps(blobmap,sort_keys=True)+'\n')
 print(name,len(plan),oldcount,len(groups),'dry passed',flush=True)
 return dict(package=name,root=root,mode=mode,old_nodes=oldcount,actual_gates=len(plan),groups=len(groups),max_group=max(len(g['keys'])for g in groups),sha256sums=sums,runner_sha256=files['run-local.sh'],exact_plan_sha256=files['EXACT-PLAN.json'],source_blob_count=len(used_sources),file_count=len(blobmap),gated=[g['batch']for g in groups if g['batch']=='final-root' or g['batch'].startswith(('join-','fallback-'))])
m=[]
for root in ['4221241','4221242','4221243','4221244']:m.append(build(root,[k for k in R if k.startswith(root)and k not in omitted],root))
m.append(build('original-fallback',[x for a,f in alts.values()for x in a['old_covered']],'422124','fallback'));m.append(build('outer-join422124',['422124'],'422124','join'))
assert sum(x['old_nodes']for x in m if x['mode']!='fallback')==558 and sum(x['actual_gates']for x in m if x['mode']!='fallback')==548
(out/'MASTER-PLAN.json').write_text(json.dumps(dict(status='DORMANT SOURCE ONLY; no dispatch',root='422124',original_required=558,source_ref='7d923865ba31ab4b2c13bf9c09027958fac3e0a2',prospective_gates=548,conditional_alternatives=list(alts),fallback='Original three-node subtree only after its exact alternative definitively fails; never duplicate accepted or active scope.',packages=m),indent=2)+'\n')
