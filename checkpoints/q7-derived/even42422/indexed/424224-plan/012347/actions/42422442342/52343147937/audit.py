"""Reconcile raw Q7 log records. Usage: python3 audit.py kit_directory job-id.json ..."""
import json,sys,hashlib,base64,gzip,re
from pathlib import Path
assert __debug__
kit=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=(kit/'SHA256SUMS').read_bytes()
assert sha(raw)=='54783871bac1a3a3fa54a13f6cdd187ce63a8f61d652f7963f1f974af4a48a68'
pins={p:h for h,p in (l.split() for l in raw.decode().splitlines())}
def read(f):
 b=(kit/f).read_bytes()
 assert sha(b)==pins[f]
 return json.loads(b)
scope=read('scope.json')
cases=read('cases.json')
rows=scope['rows'];pin=scope['checker'];groups={"first":["42422442342242","42422442342241","4242244234224","42422442342234","42422442342233","424224423422322","424224423422321","42422442342232","42422442342231","4242244234223","4242244234222","4242244234221","424224423422","4242244234214","4242244234213","4242244234212","42422442342113","42422442342112","42422442342111","4242244234211","424224423421"],"second":["42422442342323","424224423423223","424224423423222","424224423423221","42422442342322","424224423423213","424224423423212","4242244234232114","42422442342321133","42422442342321132","42422442342321131","4242244234232113","4242244234232112","4242244234232111","424224423423211","42422442342321","4242244234232"],"third":["4242244234242","4242244234241","424224423424","4242244234234","42422442342333","42422442342332","424224423423313","424224423423312","424224423423311","42422442342331","4242244234233","42422442342313","42422442342312","424224423423114","424224423423113","424224423423112","424224423423111","42422442342311","4242244234231"],"join":["424224423423","42422442342"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==59 and sorted(sum(groups.values(),[]))==sorted(rows)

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
print(json.dumps(dict(recovery={161967848210:[52365452705,"5eb65284aa943d5661875abf45b03cd903cecb0f"],161931272287:[52354771530,'36b51d22205f3dcf4d0145b8a6cda2d3b63efad5']},run=52343147937,head='48f74af675d70cde342de93e381b1a4047e1a49f',checker=pin,complete=len(closed)==59,roots=roots,remaining=sorted(set(rows)-closed),receipts=evidence),sort_keys=True,separators=(',',':')))
