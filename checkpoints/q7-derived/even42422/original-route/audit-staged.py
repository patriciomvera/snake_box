"""Reconcile raw Q7 log records. Usage: python3 audit.py kit_directory job-id.json ..."""
import json,sys,hashlib,base64,gzip,re
from pathlib import Path
assert __debug__
kit=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=(kit/'SHA256SUMS').read_bytes()
assert sha(raw)=='c7f3007e783679230e3c977fd8bb6ec522d35d74650ac0d253dd59e76a2f8ae4'
pins={p:h for h,p in (l.split() for l in raw.decode().splitlines())}
def read(f):
 b=(kit/f).read_bytes()
 assert sha(b)==pins[f]
 return json.loads(b)
scope=read('scope.json')
cases=read('cases.json')
rows=scope['rows'];pin=scope['checker'];groups={"42422441":["42422441"],"4242244231441":["424224423144142","424224423144141","42422442314414","42422442314413","424224423144123","424224423144122","4242244231441212","4242244231441211","424224423144121","42422442314412","424224423144114","4242244231441133","4242244231441132","4242244231441131","424224423144113","424224423144112","424224423144111","42422442314411","4242244231441"],"4242244231442":["424224423144242","424224423144241","42422442314424","42422442314423","424224423144224","4242244231442233","4242244231442232","42422442314422312","42422442314422311","4242244231442231","424224423144223","424224423144222","4242244231442212","4242244231442211","424224423144221","42422442314422","4242244231442142","4242244231442141","424224423144214","4242244231442134","42422442314421332","42422442314421331","4242244231442133","42422442314421322","42422442314421321","4242244231442132","4242244231442131","424224423144213","4242244231442122","4242244231442121","424224423144212","4242244231442112","4242244231442111","424224423144211","42422442314421","4242244231442"],"424224423144b":["42422442314434","424224423144333","4242244231443322","4242244231443321","424224423144332","424224423144331","42422442314433","42422442314432","424224423144313","424224423144312","424224423144311","42422442314431","4242244231443","42422442314442","42422442314441","4242244231444"],"join":["424224423144"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
rows={k:rows[k] for k in sum(groups.values(),[])}
assert len(rows)==73 and sorted(sum(groups.values(),[]))==sorted(rows)

assert sorted(i for v in rows.values() for i in v['children'])==sorted(set(rows)-{'42422441','424224423144'})
for root,keys in groups.items():
 if root=='join': continue
 prefixes=[root] if root!='424224423144b' else ['4242244231443','4242244231444']
 assert keys==sum((sorted((k for k in rows if k.startswith(p)),reverse=True) for p in prefixes),[])
 seen=set()
 for k in keys:
  assert set(rows[k]['children'])<=seen
  seen.add(k)
receipts={};jobs={};evidence={}
for fn in map(Path,sys.argv[2:]):
 data=json.loads(fn.read_bytes())
 for key,v in data.items():
  assert key not in receipts
  assert fn.stem.isdecimal() and v.get('status')=='ACCEPTED'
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
print(json.dumps(dict(scope=['42422441','424224423144'],checker=pin,complete=len(closed)==73,roots=roots,remaining=sorted(set(rows)-closed),receipts=evidence),sort_keys=True,separators=(',',':')))

