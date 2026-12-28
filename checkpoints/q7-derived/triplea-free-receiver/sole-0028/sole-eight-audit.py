from pathlib import Path
import json,hashlib,urllib.request,collections,concurrent.futures
from splitA import decode, proof_hyps, restrict, reduction, child_source
from decodeA import res
P=json.load(open('activation-plan.json'))
keys=['0028','0007','0022','0094','0005','0042','0108','0184']
out=Path('sole-eight-candidates');out.mkdir(exist_ok=True)
def fetch(pin):
 b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=60).read()
 assert hashlib.sha256(b).hexdigest()==pin['sha256']
 return b.decode()
def canonical(d):
 old=d['nodes'];p=[];rep={};same={};cost={};opts=[]
 for i,n in enumerate(old):
  if i not in d['live']:continue
  m=n['mask']
  if 'root_slot'in n:new=dict(n);v=0
  else:
   a,b=(rep[x]for x in n['parents']);assert res(p[a]['mask'],p[b]['mask'],d['mask'])[0]==m
   new={'mask':m,'parents':(a,b),'pivot':n['pivot']};v=min(1+cost[a]+cost[b],10**15)
  if m in same and cost[same[m]]<=v:rep[i]=same[m]
  else:rep[i]=len(p);p.append(new);same[m]=rep[i];cost[rep[i]]=v
  if not m&~d['goal']:opts.append(rep[i])
 best=None
 for g in sorted(set(opts)):
  live=set();todo=[g]
  while todo:
   j=todo.pop()
   if j in live:continue
   live.add(j);todo.extend(p[j].get('parents',()))
  val=sum('parents'in p[j]for j in live)
  if best is None or val<best:best=val
 return best
def options(d,par,target):
 _,hs=proof_hyps(par,target.rsplit('.H',1)[1]);assigned={v for v,_ in hs}
 counts=collections.Counter(x['pivot']for i,x in enumerate(d['nodes'])if i in d['live'] and x.get('pivot')is not None and 1<=x['pivot']<=128 and x['pivot']not in assigned)
 candidates=[]
 for v,_ in counts.most_common(6):
  a,b=restrict(d,v,False),restrict(d,v,True)
  if a is not None and b is not None:candidates.append((max(a['steps'],b['steps']),v,a,b))
 return sorted(candidates,key=lambda x:x[:2])
def go(src,par,target,staged,recs):
 d=decode(src)
 if d['steps']<=20000 and len(src.encode())<=524288:
  staged['proofs/'+target+'.lean']=src; recs.append({'target':target,'kind':'proof','steps':d['steps'],'max_slot':d['max_slot'],'bytes':len(src.encode()),'sha256':hashlib.sha256(src.encode()).hexdigest()});return True
 body,hs=proof_hyps(par,target.rsplit('.H',1)[1])
 for mx,v,a,b in options(d,par,target)[:1]:
  if mx>20000: return False
  try:
   r,_=reduction(target,v,body,hs)
   children=[child_source(src,d,z,target,v,val,body,hs)for z,val in [(a,False),(b,True)]]
  except AssertionError:return False
  if any(len(s.encode())>524288 for _,s,_ in children):return False
  staged['reductions/'+target+'.R1.lean']=r; recs.append({'target':target,'kind':'reduction','pivot':v,'sha256':hashlib.sha256(r.encode()).hexdigest(),'bytes':len(r.encode()),'children':[t for t,s,i in children]})
  return all(go(s,r,t,staged,recs)for t,s,i in children)
 return False
def run(k):
 c=P['cases']['tripa_'+k];target=c['target'];src=fetch(P['pins'][c['file']]);par=fetch(P['pins'][c['inputs'][-1]]);d=decode(src)
 data={'key':'tripa_'+k,'target':target,'original_sha256':c['sha256'],'steps':d['steps'],'max_slot':d['max_slot'],'bytes':len(src.encode()),'canonical_best':canonical(d),'ordered_lineage':[{'path':f,'sha256':P['pins'][f]['sha256']} for f in c['inputs']]}
 options0=options(d,par,target); data['one_split_choices']=[{'pivot':v,'steps':[a['steps'],b['steps']]}for mx,v,a,b in options0]; staged={};recs=[]
 if k=='0028':
  base=Path('oom-split-candidates/tripa_0028');r=(base/'reduction.lean').read_text();s1=(base/'child1.lean').read_text();s2=(base/'child2.lean').read_text();assert hashlib.sha256(r.encode()).hexdigest()=='4b18f01caa349977a35da16bcf6fbcebb2f24e9d3836caab57aafd23f624848f'
  staged['reductions/'+target+'.R1.lean']=r;recs.append({'target':target,'kind':'reduction','pivot':124,'sha256':hashlib.sha256(r.encode()).hexdigest(),'bytes':len(r.encode()),'children':[target+'.R1.H1',target+'.R1.H2']})
  ok=go(s1,r,target+'.R1.H1',staged,recs) and go(s2,r,target+'.R1.H2',staged,recs)
 else:ok=go(src,par,target,staged,recs)
 data['complete_safe_scope']=ok
 if ok:
  data['nodes']=recs
  for f,s in staged.items():
   q=out/k/f;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s)
 (out/(k+'.json')).write_text(json.dumps(data,indent=2)+'\n');print(k,'steps',d['steps'],'canonical',data['canonical_best'],'best pair',data['one_split_choices'][:1],'safe',ok,'nodes',len(recs) if ok else 0,flush=True)
with concurrent.futures.ThreadPoolExecutor(2) as ex:list(ex.map(run,keys))
