"""Run with Python 3, assertions enabled. Only recorded jobs are counted."""
from pathlib import Path
import json,hashlib,base64,gzip,re
assert __debug__
here=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
old=(here.parent/'batch6-verification/result.json').read_bytes()
batch=(here.parent/'batch32/batch32.json').read_bytes()
assert sha(old)=='1b48a36745a97c54d9ad0975a52b30f6d70fecda00a56adedc74784ad347bba9'
assert sha(batch)=='41840e8704cf31e5bc11393c14d140b4986ea6cc7111eee1268d769a9b3e256e'
base=json.loads(old);rows=base['rows'];spec=json.loads(batch);pin=spec['checker']
assert base['checker']==pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
hf='6b325664de475a52db2ef3e7'
hb=(here.parent/'bounded41113/bounded41113.json').read_bytes()
assert sha(hb)=='7e5c2ec79b369130d43dbc1777c5e5c31a6dbd80dc79fa2b161b4ed53bf72f02'
spec['rows']['42422241113']=json.loads(hb)['rows']['42422241113']
schedule={"161734300618":["424222112","424222113","424222141","4242221211","4242221311"],"161734300658":["42422221121","424222311124","42422231212","4242223211","42422221211","42422231123","42422231122","42422221114","4242222212"],"161734300832":["42422221113","424222222","4242223122","42422231114","4242222122","42422221123","42422221122","424222311132","42422231213"],"161747700345":["42422231121","424222311131","42422231211","424222322","42422221212","42422222111","42422222112","4242223212","42422222113"],"6b325664de475a52db2ef3e7":["42422241113"]}
names=sum(schedule.values(),[])
assert sorted(names)==sorted(spec['rows']) and len(names)==33
before={k for k,v in rows.items() if v['closed']}
prior={k for k,v in rows.items() if v['accepted']}
assert len(prior)==183 and prior.isdisjoint(names)
for k in names:
 s=spec['rows'][k];v=rows[k]
 assert all(v[t]==s[t] for t in ('children','target','file'))
 assert v['children']==[p['id'] for p in s.get('prerequisites',[])]
 assert sorted(t['id'] for t in s['descendants'])==sorted(x for x in rows if x!=k and x.startswith(k))
 for p in s['descendants']:
  c=rows[p['id']]
  assert c['closed'] and c['accepted'] and c['guard']=='ok' and c['verdict']==p['verdict_sha256']
  assert all(c[t]==p[t] for t in ('job','run','source','ordered_chain'))
evidence={}
for j,keys in schedule.items():
 job=int(j) if j!=hf else hf
 p=here/(j+'.json')
 if not p.exists():continue
 raw=p.read_bytes();records=json.loads(raw)
 assert list(records)==['even4_delivery'+k for k in keys]
 evidence[j]=sha(raw)
 for k in keys:
  d=records['even4_delivery'+k];v=rows[k];s=spec['rows'][k]
  h,*parents=d['lineage']
  assert h==s['source'] and parents==[a[1] for a in s['parents']]
  chain=parents[0]
  for u in parents[1:]+[h]:chain=sha(bytes.fromhex(chain+u))
  assert chain==s['ordered_chain']
  v.update(source=h,ordered_chain=chain,previous_job=v.get('job'));v.pop('reason',None)
  b={}
  for f,(n,checksum,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==checksum
  v.update(job=job,run=(hf if j==hf else 52301036603 if job==161747700345 else 52297037075))
  if d.get('status')!='ACCEPTED':
   v['reason']=json.loads(b.get('verdict.json',b'{}')).get('reason','no accepted verdict')
   continue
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
  assert re.findall(r'(?m)^Proposed ancestor (\S+) ([a-f0-9]{64})$',b['lint.log'].decode())==[(Path(path).name,digest) for path,digest in s['parents']]
  if j==hf:
   assert sha(b['verdict.json'])=='e010608fbce499b5aaec3fa888f449cd1333bb69d9c68cb35d0e896f96953320'
   assert h=='3fdb4331746dbb3395cae177e8f9c7541fc9af26ece3c9f143f61f91c03a3b54'
  v.update(accepted=True,verdict=sha(b['verdict.json']),guard='ok',axioms=m[1])
summary={}
for k in sorted(rows,reverse=True):
 v=rows[k]
 assert v['children']==sorted(x for x in rows if x[:-1]==k)
 v['closed']=v['accepted'] and all(rows[c]['closed'] for c in v['children'])
 if k in before:assert v['closed']
 if k in base['scope'] or v['children'] and v['closed'] and k not in before:
  z=[x for x in rows if x.startswith(k)]
  summary[k]=dict(accepted=sum(rows[x]['accepted'] for x in z),total=len(z),closed=v['closed'])
print(json.dumps(dict(scope=summary,checker=pin,rows=rows,runs=[52297037075,52301036603,hf],raw=evidence,new_subtrees=sorted(k for k in summary if k not in before and rows[k]['children'] and summary[k]['closed']),remaining=sorted(k for k,v in rows.items() if not v['accepted'])),sort_keys=True,separators=(',',':')))
