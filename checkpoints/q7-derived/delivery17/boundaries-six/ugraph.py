import json,sys
from pathlib import Path
import gzip,hashlib
group=sys.argv[1]
p=Path('/workspace/higher/resume/next/Seven')/group
assert hashlib.sha256((p/'p.lrat.gz').read_bytes()).hexdigest()==json.load(open('audit-'+group+'.json'))['trace']
def bm(c):
 return sum(1<<(2*abs(x)+(x<0)) for x in set(c))
with (p/'p.cnf').open() as f:
 assert next(f).strip()=='p cnf 3564 16780'
 base=[0]+[bm(map(int,l.split()[:-1])) for l in f]
D={}
for l in gzip.open(p/"p.lrat.gz","rt"):
 a=l.split()
 if a[1]=='d':continue
 i=int(a[0]);j=a.index('0')
 D[i]=(bm(map(int,a[1:j])),list(map(int,a[j+1:-1])))
goal=i
use={goal}
for i in reversed(D):
 if i in use:use.update(D[i][1])
print(len(use),sum(len(d[1]) for i,d in D.items() if i in use),flush=True)
def neg(x):return ((x&even)<<1)|((x&odd)>>1)
even=sum(1<<(2*i) for i in range(3565))
odd=even*2
masks=base[:]
out={i:i for i in range(len(base))}
from array import array
A=array('I',[0])*len(base)
B=array('I',[0])*len(base)
K=array('I',[0])*len(base)
cache={c:i for i,c in enumerate(base) if i}
for i,(c,refs) in D.items():
 if i not in use:continue
 stk=[]
 ass=c
 for j in refs:
  idx=out[j];u=masks[idx]
  v=u&~ass
  if v==0:break
  if v&(v-1):raise Exception((i,j))
  if neg(v)&ass:continue
  stk.append((idx,v));ass|=neg(v)
 else:raise Exception(('missing',i))
 for b,p in reversed(stk):
  q=neg(p)
  if not q&u:continue
  u=(u^q)|(masks[b]^p)
  if u in cache:idx=cache[u];continue
  a,b=(idx,b) if q&even else (b,idx)
  idx=len(masks);masks.append(u);cache[u]=idx;A.append(a);B.append(b);K.append((p.bit_length()-1)//2)
 assert not u&~c
 out[i]=idx

goal=out[goal]
print('goal',goal,flush=True)
del D,out,cache,use
n=len(masks)
vis=bytearray(n)
vis[goal]=2
for i in reversed(range(len(base),n)):
 if vis[i]:
  for x in (A[i],B[i]):
   if vis[x]<2:vis[x]+=1
print(n,vis.count(1)+vis.count(2),flush=True)
roots=[(i,base[i]) for i in range(len(base)) if vis[i]]
print(len(roots),goal,len(masks))
p=Path('/workspace/higher/resume/next/Seven')/group
assert masks[goal]==0
assert dict(roots)==dict(tuple(map(int,l.split())) for l in (p/'root_ids').read_text().splitlines())
print("matching roots",flush=True)
