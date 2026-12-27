from itertools import permutations,combinations
from collections import Counter
from pathlib import Path
from functools import reduce
from operator import or_
pbase=[0,40,48]
donors=[pbase+[n] for n in [7,9,11,25,33]]
N={x:{x^(1<<i) for i in range(6)} for x in range(64)}
coords=list(permutations(range(6)))
allp=[(p,[sum(((x>>i)&1)<<j for j,i in enumerate(p)) for x in range(64)]) for p in coords]
lookup={}
for i,root in enumerate(donors):
 for pi,(p,m) in enumerate(allp):
  inv=[m.index(x) for x in range(64)]
  for v in range(64):
   key=tuple(sorted(inv[x^v] for x in root))
   lookup.setdefault(key,(i,pi,v))
possible=[a for a in range(64) if all(a!=x and a not in N[x] for x in pbase)]
assert len(possible)==48
stats=Counter();rows=[];mapping=[]
for ai,x in enumerate(possible):
 row=[]
 for bi in range(ai+1,48):
  y=possible[bi];cs=[]
  for ci in range(bi+1,48):
   z=possible[ci];d=pbase+[x,y,z]
   if any(b in N[a] for a,b in combinations(d,2)):
    code=0;stats['adj']+=1
   else:
    cap=next((sum(1<<i for i in idx) for k in range(3,7) for idx in combinations(range(6),k) if len({d[i].bit_count()%2 for i in idx})==1 and len(set.union(*(N[d[i]] for i in idx)))>2*k+9),None)
    if cap:
     code=cap;stats['cap']+=1
    else:
     rr=next((lookup.get(tuple(sorted(t))) for t in combinations(d,4) if tuple(sorted(t)) in lookup),None)
     assert rr is not None,(x,y,z)
     i,pi,v=rr
     code=64+(pi*64+v)*5+i
     stats[f'root{i}']+=1
   cs.append(code);mapping.append([x,y,z,code])
  row.append(cs)
 rows.append(row)
def arr(a):return '#['+', '.join(arr(x) if isinstance(x,list) else str(x) for x in a)+']'
permcode=lambda p:sum(x*6**i for i,x in enumerate(p))
perms=[[permcode(p),permcode([p.index(i) for i in range(6)])] for p in coords]
out=open('GeometryData.lean','w')
out.write('namespace Triangle6\n')
out.write('def candidates : Array Nat := '+arr(possible)+'\n')
out.write('def permutations : Array (Nat × Nat) := #[\n'+',\n'.join(f'({a}, {b})' for a,b in perms)+'\n]\n')
out.write('def witnesses : Array (Array (Array Nat)) := #[\n'+',\n'.join(arr(r) for r in rows)+'\n]\n')
out.write('end Triangle6\n')
print(stats,len(mapping))
Path('geometry-witness.json').write_text(__import__('json').dumps({'candidates':possible,'permutations':perms,'witnesses':mapping,'counts':dict(stats)},separators=(',',':')))
