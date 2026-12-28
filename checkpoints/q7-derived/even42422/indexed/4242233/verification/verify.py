"""Check the two public sibling receipt sets without recompiling any source."""
import json,hashlib,sys,base64,gzip,re
from pathlib import Path
here=Path(__file__).resolve().parent
base=Path(sys.argv[1])
def sha(b):return hashlib.sha256(b).hexdigest()
def read(f,h):
 b=f.read_bytes()
 assert sha(b)==h
 return json.loads(b)
a=read(base/'index.json','4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450')
sealed=read(base/'warm/recursive-4242231.json','dbc04f68a7ea503809f4bbc7257ca0d1f8bbd90726bd34b2dcb571ff380ff869')
assert sealed['closed'] and sealed['accepted']==165
scope=read(here/'out/scope.json','b32815f927203a957d6d10f181c2a0a9466dc61f51c45ce2d7bd0fbf7c8b505a')
pin=a['oma']
graph=a['nodes']
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
root='4242233'
tree=scope['tree']
rows={}
for k in sorted(graph):
 if not k.startswith(root):continue
 _,h,ch,n=graph[k]
 t=a['target']+''.join('.R1.H'+i for i in k)
 f='reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'
 if k.startswith(root):
  v=tree[k]
  assert (v['original'],v['subgoals'],v['target'],v['file'])==(h,n,t,f)
  h=v['source']
  parent=rows[k[:-1]]['ordered_chain'] if k!=root else graph[k[:-1]][2]
  ch=sha(bytes.fromhex(parent+h))
 rows[k]=dict(source=h,ordered_chain=ch,target=t,file=f,children=[k+str(i+1) for i in range(n)],accepted=False)
schedule={161511262466:scope['plan']['left'],161511262818:scope['plan']['right']}
assert sorted(sum(schedule.values(),[]))==sorted(rows)
for job,keys in schedule.items():
 p=here/(str(job)+'.json')
 if not p.exists():continue
 records=json.loads(p.read_bytes())
 assert list(records)==['even4_delivery'+k for k in keys]
 for k in keys:
  v=rows[k];d=records['even4_delivery'+k];h,*parents=d['lineage']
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
  v.update(job=job,run=52228697158)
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
prior=read(base/'indexed/4242232/verification/result.json','1170dff5b590550daf720cff7ece7eb47ffdcc2b5bf8765a35b5cbd733678174')
assert all(prior['scope'][t]['closed'] for t in ['4242232','4242234'])
rows.update(prior['rows'])
for k,v in sealed['rows'].items():
 assert v['closed'] and v['guard']=='ok'
 rows[k]=dict(accepted=True,source=v['source_sha256'],ordered_chain=v['ordered_chain_sha256'],children=v['children'],target=v['target'],verdict=v['verdict_sha256'],axioms=v['axioms'],guard='ok',evidence=v['evidence'])
key='424223'
r=read(here/'parent.receipt.json','9b3b522b9b4b270c15f6cf06eadf12f6729f2beb539be7c7a660e6bb811b9dcc')
y=read(here/'parent.verdict.json','0fa5087e98ff6ba33a3ed4bf13eb69712650fe0af880fd7c7ec98bdcc18c4bbf')
assert y['ok'] and y['verdict']=='accepted' and len(y['hypotheses'])==4 and 'OMA guard: ok' in y['log'] and y['log'].endswith('[propext,\n Quot.sound]')
assert r['verdict_sha256']==sha((here/'parent.verdict.json').read_bytes())
t=a['target']+''.join('.R1.H'+i for i in key)
assert y['file']=='reductions/'+t+'.R1.lean' and r['paths'][y['file']]==graph[key][1]
assert sorted(r['paths'].values())==sorted(tree[root]['ancestors'])
rows[key]=dict(accepted=True,source=graph[key][1],ordered_chain=graph[key][2],children=[key+i for i in '1234'],target=t,verdict=r['verdict_sha256'],axioms=['propext','Quot.sound'],guard='ok',url=r['url'])
assert set(rows)=={k for k in graph if k.startswith(key)} and len(rows)==260
summary={}
for k in sorted(rows,reverse=True):
 v=rows[k]
 assert v['children']==[k+str(i+1) for i in range(graph[k][3])]
 assert v['target']==a['target']+''.join('.R1.H'+i for i in k)
 parent=rows[k[:-1]]['ordered_chain'] if k!=key else graph[k[:-1]][2]
 assert v['ordered_chain']==sha(bytes.fromhex(parent+v['source']))
 v['closed']=v['accepted'] and all(rows[c]['closed'] for c in v['children'])
 if k in tree and v['accepted']:assert v['closed']
 if len(k)<=7:
  s=[i for i in rows if i.startswith(k)]
  summary[k]=dict(total=len(s),accepted=sum(rows[i]['accepted'] for i in s),closed=v['closed'])
print(json.dumps(dict(checker=pin,root=key,scope=summary,open_keys=sorted(k for k,v in rows.items() if not v['accepted']),rows=rows),sort_keys=True,separators=(',',':')))

