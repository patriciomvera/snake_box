"""Verify the isolated C4 4242244 reduction from public GitHub Actions receipt lines. No Lean call."""
from pathlib import Path
import json,base64,re,gzip,hashlib
assert __debug__
root=Path(__file__).resolve().parent
spine=root.parent
kit=spine/'kit'
sha=lambda x:hashlib.sha256(x).hexdigest()
load=lambda f:json.loads(f.read_bytes())
assert sha((kit/'SHA256SUMS').read_bytes())=='f54adb3f36c2a3c2384c847e713b884274b6135eda43aa144debc04325bb1e01'
for l in (kit/'SHA256SUMS').read_text().splitlines():
 h,p=l.split()
 assert sha((kit/p).read_bytes())==h
key='even4_delivery4242244'
cases=load(kit/'cases.json')
scope=load(kit/'scope.json')
pin=scope['checker']
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and list(cases)==[key]
c=cases[key];v=scope['rows']['4242244']
assert c['sha256']==v['source']=='84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949'
assert c['subgoals']==4 and v['children']==['42422441','42422442','42422443','42422444']
assert len(c['inputs'])==9
assert sha((spine/'audit.py').read_bytes())=='aac765013b560d6cc0466ff2f3dae0ff1404ae1935d8aa615744f82aaa4c5151'
exec((spine/'audit.py').read_text())
prior=audit(load(spine/'raw.json'),c['inputs'],lambda s:(kit/s).read_bytes(),pin)
assert prior==[q['evidence']for q in load(spine/'chain.json')[:9]]
e=(root/'markers.txt').read_text().splitlines()
assert e[0]==e[2]=='Q7_PLAN 4242244 even4_delivery4242244'
lines=[l.split() for l in e[1:]]
assert lines[0]==['Q7_LINEAGE',key,v['source'],*v['ancestors']]
assert lines[1]==['Q7_PLAN','4242244',key]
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
assert len(y['hypotheses'])==4 and y['type']=='reduction'
assert lint['ok'] and all(y.get(k)==lint.get(k)==load(spine/'lint.json').get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
assert anc['ok'] and len(anc['checked'])==13 and lin['rev']==pin and lin['sha256']==v['source']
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
print(json.dumps(dict(case=key,run=52592259683,job=162736511732,head='9787379ed45ad8d6228dfc81fe5d45c0c1a7663c',stage='85217898b45c7dd782bebd33eb1814746c4f9e7f',checker=pin,source=v['source'],inputs=v['ancestors'],chain=chain,target=y['target'],theorem=y['theorem'],verdict=y['verdict'],guard='ok',axioms=axes,hashes={p:sha(z)for p,z in b.items()},children=v['children'],recursiveClosure=False),indent=2))
