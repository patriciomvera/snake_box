import json,itertools
D=json.load(open('geometry-witness.json'));perms=D['permutations'];C=D['candidates'];don=[7,9,11,25,33];base=[0,40,48]
N={x:{x^(1<<i) for i in range(6)} for x in range(64)}
lookup={}
for pi,r in enumerate(itertools.permutations(range(6))):
 m=[sum(((x>>i)&1)<<j for j,i in enumerate(r)) for x in range(64)];inv=[m.index(x) for x in range(64)]
 for v in range(64):
  for i,n in enumerate(don):
   q=tuple(sorted(inv[x^v] for x in base+[n]))
   lookup.setdefault(q,64+(pi*64+v)*5+i)
used=[]
for x in C:
 l=base+[x]
 code=lookup.get(tuple(sorted(l)),None)
 if code is None:
  code=next((sum(1<<i for i in idx) for k in range(3,5) for idx in itertools.combinations(range(4),k) if len({l[i].bit_count()%2 for i in idx})==1 and len(set.union(*(N[l[i]] for i in idx)))>2*k+9),None)
 used.append(code)
res=[x for x,c in zip(C,used) if c is None]
witness={(x,y,z):k for x,y,z,k in D['witnesses']}
triples=[[[witness[x,y,z] for z in res[j+1:]] for j,y in enumerate(res) if j>i] for i,x in enumerate(res)]
# compact perms for only used permutation IDs
allcodes=[c for c in used if c is not None] + [c for row in triples for sub in row for c in sub]
pis=sorted({(c-64)//5//64 for c in allcodes if c>=64})
def conv(c):
 if c is None:return 1 # sentinel identified separately
 if c<64:return c
 return 64+pis.index((c-64)//5//64)*320+(c-64)%320
def arr(a):return '#['+', '.join(arr(x) if isinstance(x,list) else str(x) for x in a)+']'
with open('GeometryData.lean','w') as f:
 f.write('namespace Triangle6\n')
 f.write('def candidates : Array Nat := '+arr(C)+'\n')
 f.write('def singleCodes : Array Nat := '+arr([conv(c) for c in used])+'\n')
 f.write('def remainder : Array Nat := '+arr(res)+'\n')
 f.write('def permutations : Array (Nat × Nat) := #[\n'+',\n'.join('(%d,%d)'%tuple(perms[i]) for i in pis)+'\n]\n')
 f.write('def witnesses : Array (Array (Array Nat)) := #[\n'+',\n'.join(arr([[conv(c) for c in sub] for sub in row]) for row in triples)+'\n]\nend Triangle6\n')
print('res',res,'perms',len(pis),'triples',len(list(itertools.combinations(res,3))))
