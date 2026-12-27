import json,hashlib,array,collections,time
from pathlib import Path
T=json.loads("[{\"k\":\"pair6_delivery2411114111111\",\"tail\":\"f 42 → f 76 → f 96 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,-76,-96,64,-97]]},{\"k\":\"pair6_delivery2411114111112\",\"tail\":\"f 42 → f 76 → ¬f 96 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,-76,96,64,-97]]},{\"k\":\"pair6_delivery2411114111121\",\"tail\":\"f 42 → ¬f 76 → f 63 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,76,-63,64,-97]]},{\"k\":\"pair6_delivery2411114111122\",\"tail\":\"f 42 → ¬f 76 → ¬f 63 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,76,63,64,-97]]},{\"k\":\"pair6_delivery2411114111131\",\"tail\":\"¬f 42 → f 120 → f 56 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,-120,-56,64,-97]]},{\"k\":\"pair6_delivery2411114111132\",\"tail\":\"¬f 42 → f 120 → ¬f 56 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,-120,56,64,-97]]},{\"k\":\"pair6_delivery241111411114\",\"tail\":\"¬f 42 → ¬f 120 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,120,64,-97]]},{\"k\":\"pair6_delivery24111141112\",\"tail\":\"f 64 → (f 97 → ¬f 112 → False)\",\"clauses\":[[-64,-97,112]]},{\"k\":\"pair6_delivery24111141113\",\"tail\":\"f 64 → f 112 → (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 91 → f 97 → False) ∧ (¬f 88 → f 97 → ¬f 126 → ¬f 127 → False)\",\"clauses\":[[-64,-112,42,66,67,81,-91,-97],[-64,-112,88,-97,126,127]]}]")
A=json.loads("[[4,32,40,-56,-63,-64,66,67,80,88,92,-96,-97,-112,114,120,-124,-126,127],[4,5,9,-12,17,28,-32,33,35,-36,-39,40,-42,-43,44,48,-62,63,-64,76,80,88,-90,92,-96,-97,104,-112,116,-120,-124,-127,128],[4,-12,15,16,24,30,-32,-38,40,-42,44,56,60,76,80,86,88,92,95,-96,-97,109,-120,-124,-126,128],[4,-12,16,-32,34,35,-36,40,-42,-43,44,52,-64,76,92,-97,104,-112,116,-120,-124,-126,-127],[4,32,-63,66,67,-79,80,88,92,-96,-97,104,-112,114,-120,-124,-126],[-38,40,44,79,80,88,92,-96,-97,104,-112,-120,-124,-126,127],[4,5,9,-12,66,67,69,73,-88,-97,-112,-124]]") # actual CNF clauses (negate assumptions)
def mask(xs):return sum(1<<(2*abs(x)+(x<0)) for x in set(xs))
targets=[(r['k'],i,c,mask(c)) for r in T for i,c in enumerate(r['clauses'])]
providers=[mask(c)for c in A]
masks=[t[3] for t in targets]+providers
M=[[]for _ in masks]
P=Path('exactR7.cnf')
assert hashlib.file_digest(P.open('rb'),'sha256').hexdigest()=='b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5'
roots=[0]
with P.open() as f:
 n,b=map(int,next(f).split()[2:]);roots += [mask(map(int,l.split()[:-1])) for l in f]
assert len(roots)==b+1
def note(i,w):
 for j,x in enumerate(masks):
  if w & ~x == 0:
   M[j].append((i,w))
for i,w in enumerate(roots[1:],1):note(i,w)
ids=array.array('I');offs=array.array('I',[0]);refs=array.array('I');sha=hashlib.sha256();start=time.monotonic()
with open('exactR7.lrat','rb') as f:
 for line in f:
  sha.update(line);x=line.split()
  if x[1]==b'd':continue
  i=int(x[0]);k=x.index(b'0');w=mask(map(int,x[1:k]))
  rr=list(map(int,x[k+1:-1]));assert rr and min(rr)>0 and max(rr)<i
  ids.append(i);refs.extend(rr);offs.append(len(refs));note(i,w)
assert sha.hexdigest()=='ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c'
print('Exact archived parse',len(ids),len(refs),'candidate sizes',[len(v)for v in M],flush=True)
ix=array.array('i',[-1])*(ids[-1]+1)
for j,i in enumerate(ids):ix[i]=j
def closure(ts,cut=frozenset()):
 seen=bytearray(ids[-1]+1);stack=list(ts);rootsused=set();cuts=set();num=hints=0
 while stack:
  i=stack.pop()
  if seen[i]:continue
  seen[i]=1
  if i in cut:cuts.add(i);continue
  j=ix[i]
  if j<0:
   assert 0<i<=b;rootsused.add(i);continue
  num+=1; rr=refs[offs[j]:offs[j+1]];hints+=len(rr);stack.extend(rr)
 return num,hints,len(rootsused),len(cuts)
cache={}
for i,w in sorted(set().union(*map(set,M))):cache[i]=closure([i])
# Cut only exact learned provider clause (same statement, no converse/relaxation).
cuts=set()
for p,ls in zip(providers,M[len(targets):]):
 cuts.update(i for i,w in ls if w==p)
cutcache={i:closure([i],cuts)for i,w in set().union(*map(set,M[:len(targets)]))}
rows=[]
for t,ls in zip(targets,M):
 k,j,c,m=t;i,w=min(ls,key=lambda iw:(cache[iw[0]],iw[0]));q,z=min(ls,key=lambda iw:(cutcache[iw[0]],iw[0]))
 rows.append({'k':k,'index':j,'target':c,'best_id':i,'best_mask':str(w),'base_cost':cache[i],'candidate_count':len(ls),'cut_best_id':q,'cut_mask':str(z),'cut_cost':cutcache[q]})
 print(rows[-1],flush=True)
rootids=[x['best_id']for x in rows];cutids=[x['cut_best_id']for x in rows]
report={'rows':rows,'existing_exact_provider_ids':sorted(cuts),'union_cost':closure(rootids),'cut_union_cost':closure(cutids,cuts),'seconds':time.monotonic()-start}
print('TOTAL',report['union_cost'],report['cut_union_cost'],'cut providers',sorted(cuts),flush=True)
json.dump(report,open('nine-residual-direct-audit.json','w'),indent=2)
