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
scope=read(here/'out/scope.json','501fe48b3901cfc9f3be41c7b87a7c24c04d7313af8c73f2dd617f201aaebdfb')
pin=a['oma']
graph=a['nodes']
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
root='4242232'
tree=scope['tree']
rows={}
for k in sorted(graph):
 if not k.startswith((root,'4242234')):continue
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
schedule={161450426052:scope['plan']['left'],161450426451:scope['plan']['right'],161354086607:[k for k in rows if k.startswith('4242234')]}
assert sorted(sum(schedule.values(),[]))==sorted(rows)
alts=read(here/'recovery/timeouts.json','915246ec633b343aa253bf33069e35eb2ec5741e44ae164a3d7d4872697e171d')
schedule[161478001562]=sorted(alts)
for job,keys in schedule.items():
 if job==161478001562:
  assert set(keys)=={k for k,v in rows.items() if k.startswith('4242234') and not v['accepted']}
  for k in keys:
   v=rows[k];u=alts[k]
   assert v['reason']=='timeout: over 30 minutes' and v['source']==u['previous'] and not v['children']
   assert sha(bytes.fromhex(rows[k[:-1]]['ordered_chain']+u['replacement']))==u['chain']
   v['prior']=dict(job=v.pop('job'),source=v['source'],reason=v.pop('reason'),run=v.pop('run'))
   v.update(source=u['replacement'],ordered_chain=u['chain'])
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
  v.update(job=job,run=52218301554 if job==161478001562 else 52179742838 if job==161354086607 else 52209681300)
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
for k,v in reversed(list(rows.items())):
 v['closed']=v['accepted'] and all(rows[c]['closed'] for c in v['children'])
 if k in tree and v['accepted']:assert v['closed']
 if len(k)<=8:
  s=[t for t in rows if t.startswith(k)]
  summary[k]=dict(accepted=sum(rows[t]['accepted'] for t in s),total=len(s),closed=v['closed'])
print(json.dumps(dict(checker=pin,prior_seal='4242231',scope=summary,rows=rows),sort_keys=True,separators=(',',':')))

