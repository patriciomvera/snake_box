"""Run with Python 3, assertions enabled. Only recorded jobs are counted."""
from pathlib import Path
import json,hashlib,base64,gzip,re
assert __debug__
here=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
old=(here.parent/'batch32-verification/result.json').read_bytes()
batch=(here.parent/'joins1/joins1.json').read_bytes()
assert sha(old)=='bad30f23fcc47b1cb41299fb18103940888175db6c9e5121d4cedb68026ab415'
assert sha(batch)=='b76a9eb2668695f0a1ad3628117e068812e50d09c570b3de282d29a588c5bb9e'
base=json.loads(old);rows=base['rows'];spec=json.loads(batch);pin=spec['checker']
assert base['checker']==pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
schedule={"161773302716":["424222131","4242222112","4242223112","42422231112"],"161773303051":["424222121","4242222111","4242222211","4242224111"],"161773303258":["42422214","424222321","4242222121","4242223121","42422231113"]}
names=sum(schedule.values(),[])
assert sorted(names)==sorted(spec['rows']) and len(names)==13
before={k for k,v in rows.items() if v['closed']}
prior={k for k,v in rows.items() if v['accepted']}
assert len(prior)==216 and prior.isdisjoint(names)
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
 job=int(j)
 p=here/(j+'.json')
 assert p.exists()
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
  v.update(job=job,run=52308639330)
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
  assert [l.split()[2:] for l in b['lint.log'].decode().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in s['parents']]
  v.update(accepted=True,verdict=sha(b['verdict.json']),guard='ok',axioms=m[1])
assert all(rows[k]['accepted'] for k in names)
summary={}
for k in sorted(rows,reverse=True):
 v=rows[k]
 assert v['children']==sorted(x for x in rows if x[:-1]==k)
 v['closed']=v['accepted'] and all(rows[c]['closed'] for c in v['children'])
 if k in before:assert v['closed']
 if k in base['scope'] or v['children'] and v['closed'] and k not in before:
  z=[x for x in rows if x.startswith(k)]
  summary[k]=dict(accepted=sum(rows[x]['accepted'] for x in z),total=len(z),closed=v['closed'])
print(json.dumps(dict(scope=summary,checker=pin,rows=rows,run=52308639330,raw=evidence,new_subtrees=sorted(k for k in summary if k not in before and rows[k]['children'] and summary[k]['closed']),remaining=sorted(k for k,v in rows.items() if not v['accepted'])),sort_keys=True,separators=(',',':')))
