import json,itertools
D=json.loads('''[["P40111",[0,40,48,11,7]],["P40111",[0,40,48,11,13]],["P40111",[0,40,48,11,19]],["P40111",[0,40,48,11,31]],["P40112",[0,40,48,11,21]],["P40112",[0,40,48,11,55]],["P40251",[0,40,48,25,11]],["P40251",[0,40,48,25,26]],["P40251",[0,40,48,25,31]],["P40252",[0,40,48,25,7]],["P40252",[0,40,48,25,14]],["P40252",[0,40,48,25,35]],["P40252",[0,40,48,25,38]],["P40331",[0,40,48,33,34]],["P40332",[0,40,48,33,7]],["P40332",[0,40,48,33,11]],["P40333",[0,40,48,33,25]],["P40333",[0,40,48,33,38]],["P40334",[0,40,48,33,31]],["P40351",[0,40,48,35,24]],["P40352",[0,40,48,35,7]],["P40352",[0,40,48,35,11]],["P40352",[0,40,48,35,37]],["P40353",[0,40,48,35,13]],["P40353",[0,40,48,35,31]],["P407",[0,40,48,7,24]],["P407",[0,40,48,7,31]],["P407",[0,40,48,7,47]],["P409",[0,40,48,9,17]],["P409",[0,40,48,9,24]],["P127",[0,12,48,7,20]],["P1221",[0,12,48,21,24]],["P1231",[0,12,48,31,20]],["P1231",[0,12,48,31,36]],["F61",[0,12,48,61]]]''')
par=lambda x:x.bit_count()%2
N=lambda x:{x^(1<<k) for k in range(6)}
def forest(edges,n):
 p=list(range(n))
 def root(i):
  while p[i]!=i:i=p[i]
  return i
 for i,j in edges:
  a,b=root(i),root(j)
  if a==b:return False
  p[a]=b
 return True
def audit(ds):
 adj={x:tuple(i for i,p in enumerate(ds)if x in N(p))for x in range(64)}
 forced={x for x,ix in adj.items()if len(ix)>=3}
 pairs=list(itertools.combinations(range(len(ds)),2));eid={e:i for i,e in enumerate(pairs)}
 valid={mask for mask in range(1<<len(pairs))if forest([e for i,e in enumerate(pairs)if mask>>i&1],len(ds))}
 profiles={}
 for ep in (0,1):
  res=[]
  for b in (0,1):
   ids=[i for i,p in enumerate(ds)if par(p)!=b];budget=8 if b==ep else 9
   limit=5 if 1-b==ep else 4
   forced0=[x for x in forced if par(x)==b];start=tuple(sum(x in N(ds[i])for x in forced0)for i in ids)
   dp={(start,len(forced0),0)}
   for x,ix in adj.items():
    if par(x)!=b or x in forced or x in ds or not ix:continue
    nd=set()
    for k,c,edges in dp:
     y=tuple(k[j]+(i in ix)for j,i in enumerate(ids))
     if c<budget and all(v<=limit for v in y):nd.add((y,c+1,edges))
     if len(ix)==1:nd.add((k,c,edges))
     elif len(ix)==2:
      bit=1<<eid[ix]
      if not edges&bit and (edges|bit) in valid:nd.add((k,c,edges|bit))
    dp=nd
   outside=sum(par(x)==b and not ix and x not in ds for x,ix in adj.items())
   ok=[(k,c,e)for k,c,e in dp if all(4<=v<=limit for v in k)and sum(v-4 for v in k)<=2 and c<=budget<=c+outside]
   res.append(dict(holeBudget=budget,validProfiles=len(ok),states=len(dp),minHoles=min((c for _,c,_ in ok),default=None)))
  profiles[ep]=res
 return dict(forced=sorted(forced),profiles=profiles,excluded=not any(all(r['validProfiles']>0 for r in rows)for rows in profiles.values()))
for group,ds in D:
 if len(ds)==5:
  r=audit(ds);print(group,ds,[(ep,[x['validProfiles']for x in v])for ep,v in r['profiles'].items()],r['excluded'])