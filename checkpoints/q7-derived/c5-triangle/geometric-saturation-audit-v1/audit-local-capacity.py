import json,itertools,collections
D=json.loads('''[["P40111",[0,40,48,11,7]],["P40111",[0,40,48,11,13]],["P40111",[0,40,48,11,19]],["P40111",[0,40,48,11,31]],["P40112",[0,40,48,11,21]],["P40112",[0,40,48,11,55]],["P40251",[0,40,48,25,11]],["P40251",[0,40,48,25,26]],["P40251",[0,40,48,25,31]],["P40252",[0,40,48,25,7]],["P40252",[0,40,48,25,14]],["P40252",[0,40,48,25,35]],["P40252",[0,40,48,25,38]],["P40331",[0,40,48,33,34]],["P40332",[0,40,48,33,7]],["P40332",[0,40,48,33,11]],["P40333",[0,40,48,33,25]],["P40333",[0,40,48,33,38]],["P40334",[0,40,48,33,31]],["P40351",[0,40,48,35,24]],["P40352",[0,40,48,35,7]],["P40352",[0,40,48,35,11]],["P40352",[0,40,48,35,37]],["P40353",[0,40,48,35,13]],["P40353",[0,40,48,35,31]],["P407",[0,40,48,7,24]],["P407",[0,40,48,7,31]],["P407",[0,40,48,7,47]],["P409",[0,40,48,9,17]],["P409",[0,40,48,9,24]],["P127",[0,12,48,7,20]],["P1221",[0,12,48,21,24]],["P1231",[0,12,48,31,20]],["P1231",[0,12,48,31,36]],["F61",[0,12,48,61]]]''')
par=lambda x:x.bit_count()%2
N=lambda x:{x^(1<<k) for k in range(6)}
def audit(ds):
 adj={x:tuple(i for i,p in enumerate(ds)if x in N(p)) for x in range(64)}
 # Non-double column adjacent to >=3 ports forced empty by induced vertex degree <=2.
 forced={x for x,ix in adj.items() if len(ix)>=3}
 if set(ds)&forced:return None
 mins=[];old=[];states=[]
 for b in (0,1):
  ids=[i for i,p in enumerate(ds) if par(p)!=b]
  need=tuple(max(0,4-sum(x in forced for x in N(ds[i])))for i in ids)
  dp={tuple(0 for i in ids):0}
  for x,ix in adj.items():
   if par(x)!=b or x in forced or x in ds or not ix:continue
   nd=dict(dp)
   for k,c in dp.items():
    y=tuple(min(n,k[j]+(i in ix)) for j,(i,n) in enumerate(zip(ids,need)))
    nd[y]=min(nd.get(y,999),c+1)
   dp=nd
  v=dp.get(need,999)+sum(par(x)==b for x in forced)
  mins.append(v)
  old.append(max((len(set().union(*(N(ds[i])for i in si)))-2*len(si)for r in range(len(ids)+1)for si in itertools.combinations(ids,r)),default=0))
  states.append(len(dp))
 return dict(old=old,minimum=mins,forced=sorted(forced),states=states,excluded=any(x>9 for x in mins) or sum(mins)>17)
for group,ds in D:
 if len(ds)==5:
  print(group,ds,audit(ds))