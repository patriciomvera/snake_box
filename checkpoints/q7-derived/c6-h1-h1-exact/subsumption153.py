from pathlib import Path
import sys,json,pickle,hashlib
from array import array
g=sys.argv[1]
H=lambda s:hashlib.sha256(Path(s).read_bytes()).hexdigest()
record=json.loads((Path(__file__).resolve().parent/'DAG-148.json').read_text())[g]
assert all(H(g+'.'+k)==v for k,v in record['files'].items())
masks,last=pickle.loads(Path(g+'.cache').read_bytes())
B=len(json.loads(Path(g+'.roots').read_text()))
t=array('I');t.frombytes(Path(g+'.chains').read_bytes())
u=0;starts=[]
while u<len(t):
 starts.append(u);u+=t[u]+1
assert u==len(t) and len(starts)+B==len(masks) and masks[-1]==0
def row(i):
 p=starts[i-B];return t[p+1:p+1+t[p]]
from collections import Counter
def lits(v):
 while v:
  bit=v&-v;yield bit.bit_length()-1;v-=bit
def compress(x):
 a,b=x['lo'],x['hi']
 ext=sorted(set(j for i in range(a,b) for j in row(i) if j<a))
 count=Counter(k for i in ext for k in lits(masks[i]))
 rank=lambda k:(count[k],k)
 def ordered(v):return sorted(lits(v),key=rank)
 # Only index clauses of width <= 8. A failed lookup has no logical role.
 tree={}
 def add(v,i):
  if v.bit_count()>8:return
  z=tree
  for k in ordered(v):z=z.setdefault(k,{})
  z.setdefault(-1,i)
 def sub(z,l,p):
  if -1 in z:return z[-1]
  for n in range(p,len(l)):
   w=z.get(l[n])
   if w is not None:
    found=sub(w,l,n+1)
    if found is not None:return found
 for j in ext:add(masks[j],j)
 vals=list(masks);alias={};edges={}
 even=((1<<4352)-1)//3
 for i in range(a,b):
  ref=row(i);j=ref[0];v=masks[j];id0=alias.get(j,j);u=vals[id0];path=[id0]
  for y in ref[1:]:
   o=masks[y];k=alias.get(y,y);w=vals[k]
   p=(v&(o>>1))&even;q=((v>>1)&o)&even
   assert p.bit_count()+q.bit_count()==1
   left=p|(q<<1);right=q|(p<<1)
   v=(v^left)|(o^right)
   if not (left&u):continue
   if not (right&w):u=w;path=[k];continue
   u=(u^left)|(w^right);path.append(k)
  assert v==masks[i] and not u&~v
  j=sub(tree,ordered(u),0)
  if j is not None:
   assert j<i and not vals[j]&~u
   alias[i]=j
  elif len(path)==1:alias[i]=path[0]
  else:
   vals[i]=u;edges[i]=path;add(u,i)
 need=set()
 for i in range(a,b):
  if last[i]>=b or i==len(masks)-1:
   k=alias.get(i,i);assert not vals[k]&~masks[i];need.add(k)
 ops=0;nr=0
 for i in range(b-1,a-1,-1):
  if i in need:
   nr+=1;ops+=len(edges[i])-1;need.update(edges[i])
 print(json.dumps(dict(g=g,depth=x['depth'],old=x['ops'],new=ops,rows=nr,skipped=x['ops']-ops)),flush=True)
for x in record['intervals'][:2]:compress(x)
