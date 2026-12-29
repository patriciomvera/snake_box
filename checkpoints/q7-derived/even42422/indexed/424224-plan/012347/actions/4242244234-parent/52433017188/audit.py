"""Reconcile raw Q7 log records. Usage: python3 audit.py kit_directory [local_receipt_cache]"""
import json,sys,hashlib,base64,gzip,re
from pathlib import Path
assert __debug__
kit=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=(kit/'SHA256SUMS').read_bytes()
assert sha(raw)=='792b0ea009bbc411d46c0d6681b18fc3b35032191d4756fd73c9dad6ff91f3d8'
pins={p:h for h,p in (l.split() for l in raw.decode().splitlines())}
def read(f):
 b=(kit/f).read_bytes()
 assert sha(b)==pins[f]
 return json.loads(b)
scope=read('scope.json')
cases=read('cases.json')
rows=scope['rows'];pin=scope['checker']
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
for f in pins:assert sha((kit/f).read_bytes())==pins[f]
import subprocess,concurrent.futures
links={"aseal":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/seal.json","0fafba93ed22070f88be8bc0edd9532505ecbc56366787315da4a484558e8355"],"161967848210":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161967848210.json","af2249ade3326f795f153f1b50c2c7671f1b9c053dad24f8c41579f8f3660efa"],"161891378619":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161891378619.json","6e1292bb7cfab5747401f118b5e64c867befad71c87f7d615864137fd7d19c27"],"161891378518":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161891378518.json","381edc246e7b408a05d40f8861123c7d4ce17a63fb9b0dbf4f3fd2ba82ae07ea"],"161931272287":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161931272287.json","677b150b70c4450733bd83c18b6f67cb03158abe717df87ab1d109ec0d1d9af7"],"acases":["0f504d1d68e66b954542fdfe536a4e7080ea6246/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/kit/cases.json","c5893be786083610567e05d1a5028d8bea829dc5185b1e32c8caaa23853bd82b"],"ascope":["0f504d1d68e66b954542fdfe536a4e7080ea6246/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/kit/scope.json","ef6f5f01f34c85383463ec8fa2af8f99bce9e1af03eff71df6a99e23bb75be13"],"bseal":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/seal.json","9fee286fcd19a3e818f933596a57040552c191fc48ec2ca230a06bffa353940c"],"162188885194":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/162188885194.json","92949c71822f62c19f0105b7bb7cdc44fb07983c5bf32ae55fb064a6b574da36"],"161976070797":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070797.json","4b1062d7697decb077fbbbbb540e27d691414f48eef94a5726ba660b8e4501e9"],"161976070884":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070884.json","6bb5f30373cf4c3a3b5094afad160566fc1bc9a33cef1c0a49700dc4136728de"],"161976070774":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070774.json","93592bbe3481abbd7044fcc1a58752f25d957696806cbb101f9345cb763e5253"],"161976070905":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070905.json","ea57d9cce258a9adad4b4f0b261ca9fe0ecf5f4940818a9f6ebe11597b2083c8"],"161976070801":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070801.json","1ab7df896f9a9416fd50d8d835ebb82c927769ee54352695f9e2dd564da8827f"],"161976070481":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070481.json","c4dbd53641fc15b143d3a5c25324c56e55bd7c225272cd3b8a64a06f213eb450"],"161976070738":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070738.json","d911385838fe4b3b19e4746c496d0179bbd7dd4eecc4b703ff24a04aea87cbf2"],"161976070926":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070926.json","692c621eb3dfda6617013e30244856074432958a3c0340929ec058a81804d520"],"161976070742":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070742.json","478ba14814d186b0fe75287778bec8abaa8819030e76328a8dc7cb2a1654276b"],"161976070939":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070939.json","fa8080029763d32a14798e3932073aaaea26e42cfdd8c85c31fa25034ce399c9"],"bcases":["fe66cb6e2c9f599b599df21a967383320bf58728/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/kit/cases.json","834180edf3a34d79c5538b7f95f3b9c81c70e6ce907f32a01206e11659a49c26"],"bscope":["fe66cb6e2c9f599b599df21a967383320bf58728/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/kit/scope.json","c59d2a433c561fd14bf34c4a257617f82663ff82532fd338979972e7caddddfc"]}
def fetch(tag):
 path,h=links[tag]
 b=(Path(sys.argv[2])/(tag+'.json')).read_bytes() if len(sys.argv)>2 else subprocess.check_output(['curl','-q','-fsSL','--retry','5','--max-time','90','https://raw.githubusercontent.com/patriciomvera/snake_box/'+path])
 assert sha(b)==h,tag
 return json.loads(b)
with concurrent.futures.ThreadPoolExecutor(4) as pool:
 docs=dict(zip(links,pool.map(fetch,links),strict=True))
receipts={};jobs={};evidence={}
for tag in ['a','b']:
 rows.update(docs[tag+'scope']['rows']);cases.update(docs[tag+'cases'])
docs['162197032723']=json.load(open('162197032723.json'))
for job,data in docs.items():
 if job.isdecimal():
  assert not data.keys()&receipts.keys()
  receipts.update(data);jobs.update({k:job for k in data})
assert len(rows)==len(receipts)==404
for k,v in rows.items():
 c=cases['even4_delivery'+k]
 assert c['file']==v['file'] and c['sha256']==v['source'] and c['target']==v['target']
 if k!='4242244234':
  assert v['ancestors']==rows[k[:-1]]['ancestors']+[rows[k[:-1]]['source']]
  assert k in rows[k[:-1]]['children']
 else:
  assert v['ancestors']==[pins[p] for p in c['inputs']] and pins[v['file']]==v['source']
 h,*tail=v['ancestors']
 for u in tail+[v['source']]:h=sha(bytes.fromhex(h+u))
 assert h==v['ordered_chain'] and v['children']==[k+str(i+1)for i in range(c['subgoals'])]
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
assert len(closed)==404 and roots==['4242244234']
for t in 'ab':
 assert docs[t+'seal']['complete']
 for k,v in docs[t+'seal']['receipts'].items():assert evidence[k]==v
print(json.dumps(dict(run=52433017188,head='34cd064cf4323bbb04308cf7ca0cce75f89e5f5a',checker=pin,complete=True,roots=roots,remaining=[],receipts=evidence),sort_keys=True,separators=(',',':')))
