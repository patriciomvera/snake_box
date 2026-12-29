import sys, json, re, itertools, hashlib
from pathlib import Path
from collections import Counter
headers=set()
def read(d,sha):
 d=Path(d)
 assert hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()==sha
 for line in (d/'SHA256SUMS').read_text().splitlines():
  h,p=line.split()
  assert hashlib.sha256((d/p).read_bytes()).hexdigest()==h
 cases=json.loads((d/'cases.json').read_text())
 rows=json.loads((d/'scope.json').read_text())['rows']
 out={}
 for name,v in cases.items():
  k=name.removeprefix('even4_delivery')
  s=(d/v['inputs'][-1]).read_text().split('def H'+k[-1]+' : Prop :=')
  assert len(s)==2
  h,l=s[1].split('False)',1)[0].rsplit('\n',1)
  headers.add(h)
  assert re.fullmatch(r' \((?:¬?f \d+ → )+',l)
  out[k]=frozenset((int(n)-1,b=='') for b,n in re.findall(r'(¬?)f (\d+)',l))
  assert all(0<=x<128 for x,b in out[k])
 return out,rows
A,R=read(sys.argv[1],'16e327b04904ff9f4cbae74d116e3f6d35bd800279dbcf910673d7592dca3e6e')
B,_=read(sys.argv[2],'b4cbf5449a74d868926048c8d77db6d40ed85848da736f51d9713bac37b0a32f')
assert len(headers)==1
assert A['4242244232']=={(15,False),(63,True)}
assert B['4242244233']=={(15,True),(77,False)}
ca=json.loads((Path(sys.argv[1])/'cases.json').read_text())
src=(Path(sys.argv[1])/ca['even4_delivery4242244232']['inputs'][-1]).read_bytes()
assert hashlib.sha256(src).hexdigest()=='825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d'
assert src.decode().split('def H4 : Prop :=')[1].startswith(next(iter(headers))+'\n (f 16 → f 78 → False)')
P={0,42,44,48}
G=[]
for perm in itertools.permutations(range(6)):
 t=[sum(((x>>i)&1)<<j for i,j in enumerate(perm)) for x in range(64)]
 for c in sorted(P):
  if {c^t[x] for x in P}==P:
   G.append([c^t[x%64]^(x&64) for x in range(128)])
assert len(G)==8
g=G[1]
assert all(g[x]==(x%16+(1-x//32)*16+(1-x//16%2)*32) for x in range(64))
assert all(g[g[x]]==x and x//64==g[x]//64 for x in range(128))
assert {g[x] for x in P}==P
assert all((x^y).bit_count()==(g[x]^g[y]).bit_count() for x in range(128) for y in range(128))
assert g[63]==15 and g[125]==77
assert {h[15] for h in G}=={15,19,21,63}
V=set(range(128))
N={x:{x^(1<<i) for i in range(7)} for x in V}
def components(v):
 v=v.copy()
 while v:
  u={v.pop()}; q=list(u)
  for x in q:
   z=N[x]&v
   v-=z;u|=z;q.extend(z)
  yield u
def prop(l):
 yes={x for x,b in l if b}|P|{x+64 for x in P}
 no={x for x,b in l if not b}
 def result(t):
  return t, {(x,True) for x in yes}|{(x,False) for x in no}
 while True:
  size=len(yes)+len(no)
  no.update(x^64 for x in yes if x%64 not in P)
  if yes&no:return result('occupancy')
  for x in sorted(yes):
   if len(N[x]&yes)>2:return result('degree upper')
   if len(N[x]&yes)==2:no.update(N[x]-yes)
   opts=N[x]-no
   if len(opts)<1+(x>=64):return result('degree lower')
   if len(opts)==1+(x>=64):yes.update(opts)
  for b in [0,1]:
   color={x for x in range(64) if x.bit_count()%2==b}
   occ={x%64 for x in yes}&color
   holes={x for x in color if x in no and x+64 in no}
   if len(occ)>24 or len(holes)>8:return result('balance')
   if len(occ)==24:
    no.update(color-occ);no.update(x+64 for x in color-occ)
   common={16,32} if b else {40,46}
   region=set().union(*(N[x]&color for x in P))
   if len(holes-region)+len(occ&common)>2:return result('pool')
   must=(color-holes if len(holes)==8 else set())
   if len(holes-region)+len(occ&common)==2:
    must|=color-region-holes
    for x in common-occ:no.update([x,x+64])
   for x in must:
    if x in no:yes.add(x+64)
    if x+64 in no:yes.add(x)
   ends={x for x in color-no if len(N[x]&yes)<=1}
   if not ends:return result('endpoint')
   if len(ends)==1:yes.update(ends)
   if len([x for x in color&yes if len(N[x]-no)==1])>1:return result('endpoint')
  if yes&no:return result('forced conflict')
  if len(yes)+len(no)==size:break
 for u in components(yes):
  if sum(len(N[x]&u) for x in u)>=2*len(u):return result('forced cycle')
 if not any(yes<=u and len(u)>=52 for u in components(V-no)):return result('disconnected')
 return result('open')
def hits(k,l,d):
 for i,g in enumerate(G):
  t={(g[x],b) for x,b in l}
  for j,v in d.items():
   if not k.startswith(j) and not j.startswith(k) and v<=t:return [j,i]
def audit(d):
 z={}
 for k in d:
  t,l=prop(A[k])
  z[k]=dict(local=t,literals=len(A[k]),propagated=len(l),direct=hits(k,A[k],B),transport=hits(k,l,B),peer=hits(k,l,peers),size=sum(j.startswith(k) for j in A))
 return z
peers={k:v for k,v in A.items() if R[k]['children']}
todo=[k for k in A if not k.startswith(('424224423231','424224423232'))]
z=audit(todo)
def summary(keys):
 return dict(n=len(keys),local=dict(Counter(z[k]['local'] for k in keys)),**{x:sum(bool(z[k][x]) for k in keys) for x in ['direct','transport','peer']})
print(json.dumps(dict(header_sha256=hashlib.sha256(next(iter(headers)).encode()).hexdigest(),group=[g[:64] for g in G],all=summary(todo),parents=summary([k for k in todo if k in peers]),rows=z),sort_keys=True,indent=1))
