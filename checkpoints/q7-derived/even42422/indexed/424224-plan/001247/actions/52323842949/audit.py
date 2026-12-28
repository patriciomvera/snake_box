"""Reconcile raw Q7 log records. Usage: python3 audit.py kit_directory job-id.json ..."""
import json,sys,hashlib,base64,gzip,re
from pathlib import Path
assert __debug__
kit=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=(kit/'SHA256SUMS').read_bytes()
assert sha(raw)=='c39c14e46b3a5565934cce72f25e4abb6f068b85210e8962805a674298481e37'
pins={p:h for h,p in (l.split() for l in raw.decode().splitlines())}
def read(f):
 b=(kit/f).read_bytes()
 assert sha(b)==pins[f]
 return json.loads(b)
scope=read('scope.json')
cases=read('cases.json')
rows=scope['rows'];pin=scope['checker'];groups={"first":["4242244211111111","4242244211111112","42422442111111131111","42422442111111131112","4242244211111113111","4242244211111113112","4242244211111113113","424224421111111311","424224421111111312","424224421111111313","42422442111111131","42422442111111132","42422442111111133","42422442111111134","4242244211111113","42422442111111141","42422442111111142","42422442111111143","42422442111111144","4242244211111114","424224421111111","424224421111112","424224421111113","42422442111111"],"second":["4242244211111211","42422442111112121","42422442111112122","4242244211111212","4242244211111213","424224421111121","424224421111122","4242244211111231","4242244211111232","42422442111112331","42422442111112332","4242244211111233","424224421111123","4242244211111241","42422442111112421","42422442111112422","4242244211111242","4242244211111243","424224421111124","42422442111112"],"third":["42422442111113","42422442111114","42422442111121","42422442111122","4242244211112","4242244211113","4242244211114","4242244211121","4242244211122","4242244211123","424224421112","424224421113","424224421114","42422442112","42422442113","42422442114","42422442121","42422442122","4242244212","4242244213","4242244214"],"join":["4242244211111","424224421111","42422442111","4242244211","424224421"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==70 and sorted(sum(groups.values(),[]))==sorted(rows)

receipts={};jobs={};evidence={}
for fn in map(Path,sys.argv[2:]):
 data=json.loads(fn.read_bytes())
 for key,v in data.items():
  assert key not in receipts
  receipts[key]=v;jobs[key]=fn.stem
for k in rows:
 key='even4_delivery'+k;c=cases[key];v=rows[k]
 assert c['file']==v['file'] and c['sha256']==v['source']==pins[c['file']] and c['target']==v['target']
 assert [pins[p] for p in c['inputs']]==v['ancestors']
 a=v['ancestors'];h=a[0]
 for u in a[1:]+[v['source']]:h=sha(bytes.fromhex(h+u))
 assert h==v['ordered_chain']
 assert v['children']==[k+str(i+1)for i in range(c['subgoals'])]

 for p in c['inputs']+[c['file']]:
  assert sha((kit/p).read_bytes())==pins[p]
def audit(k):
  v=rows[k];key='even4_delivery'+k
  d=receipts[key];assert d['status']=='ACCEPTED'
  h,*parents=d['lineage'];assert h==v['source'] and parents==v['ancestors']
  b={}
  for f,(n,checksum,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==checksum
  assert len(b)==8 and {p:h for h,p in (l.split() for l in b['checked.sha256'].decode().splitlines())}=={p:sha(z) for p,z in b.items() if p!='checked.sha256'}
  y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
  assert y['file']==v['file'] and y['ok'] and not y.get('errors') and y['verdict']=='accepted'
  assert y['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
  assert len(y.get('hypotheses') or [])==len(v['children'])
  assert lint['ok'] and all(y.get(z)==lint.get(z) for z in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
  assert anc['ok'] and len(anc['checked'])==4+len(parents) and lin['rev']==pin and lin['sha256']==h
  assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
  m=re.search(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
  assert m and set(re.split(r',\s*',m[1]))<={'propext','Classical.choice','Quot.sound'}

  assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
  assert [l.split()[2:]for l in b['lint.log'].decode().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(cases[key]['inputs'],parents,strict=True)]

  assert re.search(rb'^Q7_TIME .*exit=0',b['check.log'],re.M)
  evidence[k]=dict(job=jobs[key],source=v['source'],chain=v['ordered_chain'],target=v['target'],checksums=sha(b['checked.sha256']),verdict=sha(b['verdict.json']))
for key,d in receipts.items():
 assert key.startswith('even4_delivery') and key[14:] in rows
 if d.get('status')=='ACCEPTED':audit(key[14:])
closed=set()
for k in sorted(evidence,key=len,reverse=True):
 if set(rows[k]['children'])<=closed:closed.add(k)
assert closed==set(evidence)
roots=sorted(k for k in closed if k[:-1] not in closed)
print(json.dumps(dict(run=52323842949,head='79518c404a19a819ad0ff85420e4666529bb577f',checker=pin,complete=len(closed)==70,roots=roots,remaining=sorted(set(rows)-closed),receipts=evidence),sort_keys=True,separators=(',',':')))
