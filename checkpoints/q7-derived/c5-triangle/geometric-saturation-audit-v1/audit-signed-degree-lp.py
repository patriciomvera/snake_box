import json,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
D=json.loads('''[["P40111",[0,40,48,11,7]],["P40111",[0,40,48,11,13]],["P40111",[0,40,48,11,19]],["P40111",[0,40,48,11,31]],["P40112",[0,40,48,11,21]],["P40112",[0,40,48,11,55]],["P40251",[0,40,48,25,11]],["P40251",[0,40,48,25,26]],["P40251",[0,40,48,25,31]],["P40252",[0,40,48,25,7]],["P40252",[0,40,48,25,14]],["P40252",[0,40,48,25,35]],["P40252",[0,40,48,25,38]],["P40331",[0,40,48,33,34]],["P40332",[0,40,48,33,7]],["P40332",[0,40,48,33,11]],["P40333",[0,40,48,33,25]],["P40333",[0,40,48,33,38]],["P40334",[0,40,48,33,31]],["P40351",[0,40,48,35,24]],["P40352",[0,40,48,35,7]],["P40352",[0,40,48,35,11]],["P40352",[0,40,48,35,37]],["P40353",[0,40,48,35,13]],["P40353",[0,40,48,35,31]],["P407",[0,40,48,7,24]],["P407",[0,40,48,7,31]],["P407",[0,40,48,7,47]],["P409",[0,40,48,9,17]],["P409",[0,40,48,9,24]],["P127",[0,12,48,7,20]],["P1221",[0,12,48,21,24]],["P1231",[0,12,48,31,20]],["P1231",[0,12,48,31,36]],["F61",[0,12,48,61]]]''')
par=lambda x:x.bit_count()%2
N=lambda x:{x^(1<<k)for k in range(6)}
edges=[(x,y)for x in range(64)for y in N(x)if x<y]
def audit(ds,ep):
 # Variables x(v,l), z(v,l), h(physical horizontal edge,l); all in [0,1].
 # This is a continuous relaxation only. No integrality, path order, branching, or SAT.
 ix=lambda v,l:v+64*l
 iz=lambda v,l:128+ix(v,l)
 ie=lambda i,l:256+i+len(edges)*l
 n=256+2*len(edges);eq=[];ub=[]
 def E(row,b):eq.append((row,b))
 def U(row,b):ub.append((row,b))
 for v in range(64):
  for l in (0,1):
   if v in ds:E({ix(v,l):1},1)
   else:U({ix(v,0):1,ix(v,1):1},1)
   U({iz(v,l):1,ix(v,l):-1},0)
   if par(v)!=ep:E({iz(v,l):1},0)
   if sum(v in N(p)for p in ds)>=3:E({ix(v,l):1},0)
   # Horizontal incidence equals 2*x minus endpoint minus its crossing edge.
   r={ix(v,l):-2,iz(v,l):1};r.update({ie(i,l):1 for i,e in enumerate(edges)if v in e});E(r,-int(v in ds))
 for l in (0,1):
  E({iz(v,l):1 for v in range(64)},1)
  # Signed degree identity by layer (redundant but explicit and exact).
  E({ix(v,l):2*(1 if par(v)==0 else -1)for v in range(64)},sum(1 if par(p)==0 else -1 for p in ds)+(1 if ep==0 else -1))
  for i,(u,v) in enumerate(edges):
   q=ie(i,l);a=ix(u,l);b=ix(v,l)
   U({q:1,a:-1},0);U({q:1,b:-1},0);U({a:1,b:1,q:-1},1)
 # Exact projected parity counts including subtraction for double sites.
 for b in (0,1):E({ix(v,l):1 for v in range(64) if par(v)==b for l in (0,1)},(24 if b==ep else 23)+sum(par(p)==b for p in ds))
 # Contracted port-neighbor forest cuts: any shared occupied site with exactly 2
 # port neighbors in S contributes one edge of acyclic graph on S.
 for m in range(2,len(ds)+1):
  for S in itertools.combinations(ds,m):
   cand=[v for v in range(64)if sum(v in N(p)for p in ds)==2 and sum(v in N(p)for p in S)==2]
   if cand:U({ix(v,l):1 for v in cand for l in (0,1)},m-1)
 def mat(rows):
  A=lil_matrix((len(rows),n));b=[]
  for i,(r,k)in enumerate(rows):
   for j,v in r.items():A[i,j]=v
   b.append(k)
  return A.tocsr(),np.array(b)
 Ae,be=mat(eq);Au,bu=mat(ub);r=linprog(np.zeros(n),A_ub=Au,b_ub=bu,A_eq=Ae,b_eq=be,bounds=(0,1),method='highs',options={'time_limit':2.0})
 if r.status==0:
  assert np.max(np.abs(Ae@r.x-be))<1e-7 and np.max(Au@r.x-bu)<1e-7
 return dict(status=int(r.status),eq=len(eq),ineq=len(ub),variables=n,maxeq=float(np.max(np.abs(Ae@r.x-be)))if r.status==0 else None)
for group,ds in D:
 if len(ds)==5:
  r=[audit(ds,ep)for ep in (0,1)]
  print(group,ds,r)
