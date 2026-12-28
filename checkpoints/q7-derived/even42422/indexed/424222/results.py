from pathlib import Path
import json,hashlib,base64,gzip,re
here=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(f,h):
 b=f.read_bytes();assert sha(b)==h;return json.loads(b)
scope=read(here/'plan.json','e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665')
tree=scope['nodes'];pin=scope['checker']
rows={}
for k,v in tree.items():
 rows[k]=dict(source=v['source'],target=v['target'],file=v['file'],ordered_chain=v['ordered_chain'],children=[k+str(i+1)for i in range(v['subgoals'])],accepted=False)
for k,v in scope['accepted'].items():
 rows[k]=dict(v,accepted=True,children=sorted(x for x in list(tree)+list(scope['accepted']) if x[:-1]==k))
jobs={"g4":161539261196,"g7a":161539261482,"g8a":161539261498,"g6":161539261502,"g9":161539261507,"g1":161539261558,"g2":161539261600,"g3":161539261644,"g5":161539261670}
runs={j:52237549440 for j in jobs.values()}
schedule={j:scope['groups'][g] for g,j in jobs.items()}
assert len(set(sum(schedule.values(),[])))==sum(map(len,schedule.values()))
delta=read(here/'alias.json','8c5241615483f3364c4f5f9a1e8f061e56f2570a612ee21e32440cb5b35d2ecd')
fixes=[{"run":52256454758,"label":"pool1","head":"88afe0469251dc197797aac25f3beea6d044b2f3","jobs":{"161599640437":["424222113112","424222114111"],"161599640797":["42422211211112","4242221121113","424222112113"]}},{"run":52261972344,"label":"join1","head":"a1f83b51c228210a4d9385580850bb8cce4ca5ba","jobs":{"161617837842":["42422211411"]}},{"run":52264277855,"label":"join2","head":"5a62d434f33ad651164be00014d01cdf8e64a148","jobs":{"161625407924":["4242221141"]}},{"run":52266638275,"label":"join4","head":"159cc0e124808054e1ad81e7d1b38cfbe5c674a5","jobs":{"161633162434":["424222114"],"161633162907":["4242221121111"]}},{"run":52268649662,"label":"join5","head":"73c9bb4a09de4c0cf027a5d59ecd2bf95478d3c5","jobs":{"161639834960":["424222112111"]}},{"run":52271843956,"label":"pool4567","head":"1e5d33fe2cd89b2488eca7b2d26713e7fada1590","jobs":{"161650511372":["4242221311121","42422213113"],"161650511655":["424222121114"],"161650511706":["4242222111131","4242222111221"],"161650512067":["424222141111"]}}]
for wave in fixes:
 for job,keys in wave['jobs'].items():
  runs[int(job)]=wave['run'];schedule[int(job)]=keys
for job,keys in schedule.items():
 p=here/(str(job)+'.json')
 if not p.exists():continue
 records=json.loads(p.read_bytes())
 assert list(records)==['even4_delivery'+k for k in keys]
 for k in keys:
  v=rows[k];d=records['even4_delivery'+k];h,*parents=d['lineage']
  if runs[job]!=52237549440:
   assert not v['accepted']
   assert all(rows[c]['accepted'] for c in v['children'])
   if k in delta:
    patch=delta[k]
    assert v['source']==patch['original_source'] and not v['children']
    v.update(source=patch['source'],ordered_chain=patch['ordered_chain'])
   if 'job' in v:v['previous_job']=v['job']
   v.pop('reason',None)
  assert h==v['source']
  if k in tree:assert parents==tree[k]['ancestors']
  assert len(parents)==len(k)+2
  digest=sha(bytes.fromhex(''.join(parents[:2])))
  for u in parents[2:]+[h]:digest=sha(bytes.fromhex(digest+u))
  assert digest==v['ordered_chain']
  b={}
  for f,(n,checksum,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==checksum
  v.update(job=job,run=runs[job])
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
  v.update(accepted=True,verdict=sha(b['verdict.json']),guard='ok',axioms=m[1])
summary={}
for k in sorted(rows,reverse=True):
 v=rows[k]
 v['closed']=v['accepted'] and all(rows[c]['closed']for c in v['children'])
 if k in tree and v['accepted']:assert v['closed']
 if len(k)<=9 or k=='4242221111':
  z=[x for x in rows if x.startswith(k)]
  summary[k]=dict(accepted=sum(rows[x]['accepted']for x in z),total=len(z),closed=v['closed'])
print(json.dumps(dict(scope=summary,checker=pin,rows=rows,remaining=sorted(k for k,v in rows.items() if not v['accepted'])),sort_keys=True,separators=(',',':')))

