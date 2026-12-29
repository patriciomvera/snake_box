"""Reconcile raw Q7 log records. Usage: python3 audit.py kit_directory job-id.json ..."""
import json,sys,hashlib,base64,gzip,re
from pathlib import Path
assert __debug__
kit=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=(kit/'SHA256SUMS').read_bytes()
assert sha(raw)=='16e327b04904ff9f4cbae74d116e3f6d35bd800279dbcf910673d7592dca3e6e'
pins={p:h for h,p in (l.split() for l in raw.decode().splitlines())}
def read(f):
 b=(kit/f).read_bytes()
 assert sha(b)==pins[f]
 return json.loads(b)
scope=read('scope.json')
cases=read('cases.json')
rows=scope['rows'];pin=scope['checker'];groups={"424224423231":["42422442323143","42422442323142","42422442323141","4242244232314","42422442323133","424224423231322","424224423231321","42422442323132","424224423231312","424224423231311","42422442323131","4242244232313","42422442323123","42422442323122","42422442323121","4242244232312","424224423231142","424224423231141","42422442323114","424224423231133","4242244232311322","4242244232311321","424224423231132","424224423231131","42422442323113","42422442323112","424224423231112","424224423231111","42422442323111","4242244232311","424224423231"],"424224423232":["42422442323243","42422442323242","42422442323241","4242244232324","42422442323233","42422442323232","424224423232312","424224423232311","42422442323231","4242244232323","42422442323223","42422442323222","42422442323221","4242244232322","42422442323214","424224423232132","424224423232131","42422442323213","42422442323212","424224423232113","4242244232321122","4242244232321121","424224423232112","424224423232111","42422442323211","4242244232321","424224423232"],"424224423233":["4242244232333","42422442323322","42422442323321","4242244232332","42422442323314","424224423233132","424224423233131","42422442323313","42422442323312","42422442323311","4242244232331","424224423233"],"424224423234":["4242244232344","42422442323433","424224423234322","424224423234321","42422442323432","424224423234312","424224423234311","42422442323431","4242244232343","42422442323423","424224423234223","424224423234222","424224423234221","42422442323422","424224423234213","424224423234212","424224423234211","42422442323421","4242244232342","42422442323413","42422442323412","42422442323411","4242244232341","424224423234"],"join":["42422442323"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
rows={k:rows[k] for k in sum(groups.values(),[])}
assert len(rows)==95 and sorted(sum(groups.values(),[]))==sorted(rows)

receipts={};jobs={};evidence={}
for fn in map(Path,sys.argv[2:]):
 data=json.loads(fn.read_bytes())
 for key,v in data.items():
  assert key not in receipts
  if fn.stem=='162580587954':assert key=='even4_delivery42422442323'
  else:assert key.startswith('even4_delivery'+{'162459871573':'424224423231','162459872021':'424224423232','162513502302':'424224423233','162513502144':'424224423234'}[fn.stem])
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
print(json.dumps(dict(scope='42422442323',parent_run=52547402551,parent_head='0af5b4023213f8ed2e382bd11b9f2d382753ab27',second_run=52527886404,second_head='c21075b81e225cd6a068e780828b99f97f9e038d',run=52512018119,head='fb84395be16ea6b8f8d06d902ea75ec7034fd2ab',checker=pin,complete=len(closed)==95,roots=roots,remaining=sorted(set(rows)-closed),receipts=evidence),sort_keys=True,separators=(',',':')))

