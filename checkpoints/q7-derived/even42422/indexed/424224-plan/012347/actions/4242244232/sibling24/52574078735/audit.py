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
rows=scope['rows'];pin=scope['checker'];groups={"424224423241":["4242244232413","42422442324124","424224423241233","424224423241232","424224423241231","42422442324123","42422442324122","424224423241212","424224423241211","42422442324121","4242244232412","42422442324114","4242244232411342","4242244232411341","424224423241134","4242244232411332","4242244232411331","424224423241133","424224423241132","424224423241131","42422442324113","42422442324112","424224423241113","4242244232411122","4242244232411121","424224423241112","424224423241111","42422442324111","4242244232411","424224423241"],"424224423242":["42422442324244","42422442324243","424224423242422","424224423242421","42422442324242","42422442324241","4242244232424","42422442324234","424224423242332","424224423242331","42422442324233","42422442324232","424224423242312","424224423242311","42422442324231","4242244232423","42422442324223","42422442324222","424224423242212","424224423242211","42422442324221","4242244232422","42422442324214","424224423242132","424224423242131","42422442324213","42422442324212","424224423242112","424224423242111","42422442324211","4242244232421","424224423242"],"424224423243":["4242244232434","42422442324333","42422442324332","42422442324331","4242244232433","4242244232432","42422442324314","42422442324313","424224423243122","424224423243121","42422442324312","42422442324311","4242244232431","424224423243"],"424224423244":["4242244232444","42422442324434","42422442324433","42422442324432","42422442324431","4242244232443","4242244232442","424224423244142","424224423244141","42422442324414","424224423244132","424224423244131","42422442324413","424224423244122","424224423244121","42422442324412","424224423244112","424224423244111","42422442324411","4242244232441","424224423244"],"join":["42422442324"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
rows={k:rows[k] for k in sum(groups.values(),[])}
assert len(rows)==98 and sorted(sum(groups.values(),[]))==sorted(rows)

assert sorted(i for v in rows.values() for i in v['children'])==sorted(set(rows)-{'42422442324'})
for root,keys in groups.items():
 if root=='join': continue
 assert keys[-1]==root and sorted(keys)==sorted(k for k in rows if k.startswith(root))
 seen=set()
 for k in keys:
  assert set(rows[k]['children'])<=seen
  seen.add(k)
receipts={};jobs={};evidence={}
expected={"162594656099":["4242244232434","42422442324333","42422442324332","42422442324331","4242244232433","4242244232432","42422442324314","42422442324313","424224423243122","424224423243121","42422442324312","42422442324311","4242244232431","424224423243"],"162594656686":["4242244232444","42422442324434","42422442324433","42422442324432","42422442324431","4242244232443","4242244232442","424224423244142","424224423244141","42422442324414","424224423244132","424224423244131","42422442324413","424224423244122","424224423244121","42422442324412","424224423244112","424224423244111","42422442324411","4242244232441","424224423244"],"162594656825":["42422442324244","42422442324243","424224423242422","424224423242421","42422442324242","42422442324241","4242244232424","42422442324234","424224423242332","424224423242331","42422442324233","42422442324232","424224423242312","424224423242311","42422442324231","4242244232423","42422442324223","42422442324222","424224423242212","424224423242211","42422442324221","4242244232422","42422442324214","424224423242132","424224423242131","42422442324213","42422442324212","424224423242112","424224423242111","42422442324211","4242244232421","424224423242"],"162594657074":["4242244232413","42422442324124","424224423241233","424224423241232","424224423241231","42422442324123","42422442324122","424224423241212","424224423241211","42422442324121","4242244232412","42422442324114","4242244232411342","4242244232411341","424224423241134","4242244232411332","4242244232411331","424224423241133","424224423241132","424224423241131","42422442324113","42422442324112","424224423241113","4242244232411122","4242244232411121","424224423241112","424224423241111","42422442324111","4242244232411","424224423241"],"162673491559":["42422442324"]}
assert len(sys.argv)==7
for fn in map(Path,sys.argv[2:]):
 data=json.loads(fn.read_bytes())
 assert set(data)=={'even4_delivery'+k for k in expected[fn.stem]}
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
assert roots==['42422442324'] and len(closed)==98
print(json.dumps(dict(parent_run=52574078735,parent_head='7f70d2db17354eb59bb793976b4e74053ccb1f0c',child_run=52551470435,scope='42422442324',checker=pin,complete=len(closed)==98,roots=roots,remaining=sorted(set(rows)-closed),receipts=evidence),sort_keys=True,separators=(',',':')))

