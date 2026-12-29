import ast,json,itertools,collections,time,math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
groups=ast.literal_eval("[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399])]")
edges=[(a,x,x^(1<<a)) for a in range(7) for x in range(128) if not x&(1<<a)]
EI={(a,x):i for i,(a,x,y) in enumerate(edges)}
epByV=[[] for _ in range(128)]
for i,(a,x,y) in enumerate(edges):epByV[x].append(i);epByV[y].append(i)
pairs=[]
for a in range(7):
 xs=[x for x in range(128) if not x&(1<<a)]
 for x,y in itertools.combinations(xs,2):
  if (x^y).bit_count()!=2:continue
  common=[z for z in xs if (x^z).bit_count()==1 and (y^z).bit_count()==1]
  assert len(common)==2
  vs=common+[z^(1<<a)for z in common]
  pairs.append((a,EI[a,x],EI[a,y],vs))
Z0=128+len(edges);C0=Z0+len(pairs);P0=C0+len(edges)
nearby=[[]for _ in edges]
for j,(a,e,f,vs) in enumerate(pairs):nearby[e].append(Z0+j);nearby[f].append(Z0+j)
assert len(edges)==448 and len(pairs)==3360
def solve(S,profile,heavy,limit=4):
 global checks
 ts=time.monotonic();axis=[7]*7
 if profile==0:axis[heavy[0]]=9;delta=127
 else:
  for a in heavy:axis[a]=8
  delta=127^sum(1<<a for a in heavy)
 endpairs=[(x,x^delta)for x in range(128)if x<x^delta]
 assert len(endpairs)==64
 endByV=[[]for _ in range(128)]
 for j,(x,y)in enumerate(endpairs):endByV[x].append(P0+j);endByV[y].append(P0+j)
 n=P0+len(endpairs);ub=[];eq=[]
 def U(items,b):ub.append((dict(items),b))
 def E(items,b):eq.append((dict(items),b))
 # Occupancy and all edge indicators share the same 128 x variables.
 for i,(a,x,y) in enumerate(edges):
  e=128+i;U([(e,1),(x,-1)],0);U([(e,1),(y,-1)],0);U([(x,1),(y,1),(e,-1)],1)
 for q in (0,1):E([(x,1)for x in range(128)if x.bit_count()%2==q],26)
 for a in range(7):E([(128+i,1)for i,(b,x,y)in enumerate(edges)if a==b],axis[a])
 E([(P0+i,1)for i in range(64)],1)
 for v in range(128):
  E([(128+i,1)for i in epByV[v]]+[(v,-2)]+[(j,1)for j in endByV[v]],0)
  U([(j,1)for j in endByV[v]]+[(v,-1)],0)
 # Same-axis near pairs; integral z indicates both crossing ports.
 for j,(a,e,f,vs)in enumerate(pairs):
  z=Z0+j;u=128+e;v=128+f
  U([(z,1),(u,-1)],0);U([(z,1),(v,-1)],0);U([(u,1),(v,1),(z,-1)],1)
  U([(x,1)for x in vs]+[(z,3)],4)
 # Every axis has a selected fork center with at least two near-pair neighbors.
 for a in range(7):E([(C0+i,1)for i,(b,x,y)in enumerate(edges)if b==a],1)
 for i in range(len(edges)):
  U([(C0+i,1),(128+i,-1)],0);U([(C0+i,2)]+[(j,-1)for j in nearby[i]],0)

 # Exact necessary acyclicity cuts for every occupied square and every chordless six-cycle in a 3-face.
 for a,b in itertools.combinations(range(7),2):
  bits=(1<<a)|(1<<b)
  for x in range(128):
   if x&bits:continue
   U([(x,1),(x^(1<<a),1),(x^(1<<b),1),(x^bits,1)],3)
 for aa in itertools.combinations(range(7),3):
  bits=sum(1<<a for a in aa)
  sub=[sum(1<<a for a in aa if m>>aa.index(a)&1)for m in range(8)]
  for x in range(128):
   if x&bits:continue
   for v in sub:
    if v>v^bits:continue
    U([(x^w,1)for w in sub if w!=v and w!=(v^bits)],5)
 bounds=[(0,1)]*n
 for x in range(64):
  i=EI[6,x]
  bounds[128+i]=(int(x in S),int(x in S))
  if x in S:bounds[x]=bounds[x+64]=(1,1)
 def mat(rows):
  rr=[];cc=[];vv=[];rhs=[]
  for i,(d,b) in enumerate(rows):
   rhs.append(b)
   for j,c in d.items():rr.append(i);cc.append(j);vv.append(c)
  return coo_matrix((vv,(rr,cc)),shape=(len(rows),n)).tocsr(),np.array(rhs)
 A,B=mat(ub);C,D=mat(eq)
 res=linprog(np.zeros(n),A_ub=A,b_ub=B,A_eq=C,b_eq=D,bounds=bounds,method="highs-ds",options={'time_limit':limit})
 out=dict(profile=profile,heavy=heavy,axisBudgets=axis,endpointDelta=delta,status=int(res.status),message=res.message,seconds=time.monotonic()-ts,variables=n,inequalities=len(ub),equalities=len(eq))
 if res.success:
  x=res.x;out['numericMaxEqResidual']=float(max(abs(C@x-D)));out['numericMaxUbResidual']=float(max(A@x-B));out['fractionalOccupancy']=int(sum(1e-8<v<1-1e-8 for v in x[:128]))
  # Independent exact rational verification of every constraint; no numeric infeasibility claim.
  for den in [100,1000,10000,1000000]:
   rat=[Fraction(float(v)).limit_denominator(den) for v in x]
   eqerr=sum(sum(c*rat[j]for j,c in d.items())!=b for d,b in eq)
   uberr=sum(sum(c*rat[j]for j,c in d.items())>b for d,b in ub)
   berr=sum(not (lo<=q<=hi)for q,(lo,hi) in zip(rat,bounds))
   if eqerr==0 and uberr==0 and berr==0:
    out['exactRationalFeasible']=True;out['rationalValues']=[str(v)for v in rat];out['denominatorCap']=den;break
  else:out['exactRationalFeasible']=False;out['rationalizationErrors']=[eqerr,uberr,berr]
 return out
out=[]
base,cs=groups[2];assert base==[0,24,40,48,11]
for k in cs:
 S=set(base+[k//64,k%64]);rr=[]
 for profile in [0,1]:
  assignments=[(a,)for a in range(6)] if profile==0 else list(itertools.combinations(range(6),2))
  for h in assignments:
   ans=solve(S,profile,h)
   rr.append(ans)
   if ans['status']==0:break
 out.append(dict(k=k,ports=sorted(S),results=rr))
print(json.dumps(dict(schema='q7.c7.global-continuous-incidence-cycle-relaxation.v1',status='LP necessary relaxation only, no full snake/ SAT; feasible LP not proof of snake nor closure; numeric infeasible not credited without exact certificate',sets=3,variablesNotes='128 occupancy,448 edge indicators,3360 near-pair indicators,448 fork centers,64 endpoint pair weights',results=out)))
