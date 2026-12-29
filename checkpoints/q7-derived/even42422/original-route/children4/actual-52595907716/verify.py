"""Reconcile one public receipt and its exact ten prerequisites. No Lean execution."""
from pathlib import Path
import sys,subprocess,json,base64,re,gzip,hashlib
assert __debug__
root=Path(__file__).resolve().parent
kit=root.parent/'kit'
prev=root.parents[1]/'spine/actual-52592259683'
result=subprocess.check_output([sys.executable,'-I','-B',str(prev/'verify.py')])
assert result==(prev/'reduction.json').read_bytes()
parent=json.loads(result)
jobs={"42422441":162749046171,"42422442":162749045436,"42422443":162749045899,"42422444":162749045991}
k0=sys.argv[1]
job=jobs[k0]
key='even4_delivery'+k0
sha=lambda x:hashlib.sha256(x).hexdigest()
load=lambda f:json.loads(f.read_bytes())
assert sha((kit/'SHA256SUMS').read_bytes())=='c6c3d7f09bf9f4457bfe4d21ab4b2bdea537568c7370ebe87151e2c65d43f99a'
pins={}
for l in (kit/'SHA256SUMS').read_text().splitlines():
 h,p=l.split()
 pins[p]=h
for p in ['cases.json','scope.json']: assert sha((kit/p).read_bytes())==pins[p]

cases=load(kit/'cases.json')
scope=load(kit/'scope.json')
pin=scope['checker']
assert pin==parent['checker'] and sorted(jobs)==parent['children']
c=cases[key];v=scope['rows'][k0]
for p in c['inputs']+[c['file']]:assert sha((kit/p).read_bytes())==pins[p]
assert c['sha256']==v['source']==pins[c['file']] and c['target']==v['target']
assert c['subgoals']==len(v['children']) and v['children']==[k0+str(i+1) for i in range(c['subgoals'])]
assert [sha((kit/p).read_bytes())for p in c['inputs']]==v['ancestors']==parent['inputs']+[parent['source']]
assert sha((root.parent/(k0+'.lint.json')).read_bytes())==v['lint']
e=(root/(k0+'.txt')).read_text().splitlines()
assert e[0]==e[2]=='Q7_PLAN '+k0+' '+key
lines=[l.split() for l in e[1:]]
assert lines[0]==['Q7_LINEAGE',key,v['source'],*v['ancestors']]
assert lines[1]==['Q7_PLAN',k0,key]
assert lines[-1]==['Q7_HF_ACCEPTED',key]
f={}
for tag,k,*fields in lines[2:-1]:
 assert k==key
 if tag=='Q7_HF_HASH':
  p,size,h=fields
  assert p not in f
  f[p]=[int(size),h,[],None]
 else:
  assert tag=='Q7_HF_RECEIPT'
  p,i,n,x=fields
  t=f[p]
  assert int(i)==len(t[2])+1 and t[3] in (None,int(n))
  t[2].append(x);t[3]=int(n)
assert set(f)=={'verdict.json','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json','check.log','lint.log'}
b={}
for p,(size,h,x,n) in f.items():
 assert len(x)==n
 z=gzip.decompress(base64.b64decode(''.join(x),validate=True))
 assert len(z)==size and sha(z)==h
 b[p]=z
assert {p:h for h,p in (l.split()for l in b['checked.sha256'].decode().splitlines())}=={p:sha(z)for p,z in b.items()if p!='checked.sha256'}
y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
assert y['file']==c['file']==v['file'] and y['ok'] and not y.get('errors') and y['verdict']=='accepted'
assert y['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
assert len(y.get('hypotheses') or [])==c['subgoals'] and y['type']==('reduction' if c['subgoals'] else 'step')
assert lint['ok'] and all(y.get(k)==lint.get(k)==load(root.parent/(k0+'.lint.json')).get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
assert anc['ok'] and len(anc['checked'])==14 and lin['rev']==pin and lin['sha256']==v['source']
assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
matches=re.findall(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
assert len(matches)==1
axes=re.split(r',\s*',matches[0].strip())
assert set(axes)<={'propext','Classical.choice','Quot.sound'}
assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
assert [l.split()[2:]for l in b['lint.log'].decode().splitlines()if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(c['inputs'],v['ancestors'],strict=True)]
chain=v['ancestors'][0]
for h in v['ancestors'][1:]+[v['source']]:chain=sha(bytes.fromhex(chain+h))
assert chain==v['ordered_chain']
print(json.dumps(dict(case=key,run=52595907716,job=job,head='a11d38bf2ee9b865b0d3ca6499ee7dd8972a8912',stage='9d3d71d4e862e9022df688cbeb3229a4f5340ce6',checker=pin,source=v['source'],inputs=v['ancestors'],chain=chain,target=y['target'],theorem=y['theorem'],verdict=y['verdict'],guard='ok',axioms=axes,hashes={p:sha(z)for p,z in b.items()},children=v['children'],recursiveClosure=(c['subgoals']==0)),indent=2))
