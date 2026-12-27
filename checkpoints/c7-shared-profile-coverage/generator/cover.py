import itertools as I,json,functools,collections,time
G=list(I.permutations(range(6)))
PERMS=[tuple(sum(((x>>j)&1)<<i for i,j in enumerate(p)) for x in range(64)) for p in G]
XOR=[tuple(x^y for x in range(64)) for y in range(64)]
N=[sum(1<<(x^(1<<j)) for j in range(6)) for x in range(64)]
par=[x.bit_count()%2 for x in range(64)]
bans3=[(6,40,48),(0,3,63)]
bans7=[tuple(x) for x in json.load(open('archived.json'))]
def orbit(s):
 for a in s:
  for i,T in enumerate(PERMS):
   yield tuple(sorted(T[x^a] for x in s)),i,a
def check(s):
 if len(set(s))!=len(s):return (0,())
 if any((x^y).bit_count()==1 for x,y in I.combinations(s,2)):return (1,())
 for p in [0,1]:
  for k in range(2,len(s)+1):
   for t in I.combinations([x for x in s if par[x]==p],k):
    n=functools.reduce(int.__or__,(N[x] for x in t),0).bit_count()
    if n>2*k+10:return (2,t)
 # total near
 n=functools.reduce(int.__or__,(N[x] for x in s),0).bit_count()
 if n>2*len(s)+19:return (3,s)
 return None
# inverse map from current set to rep, using lookup normalized s containing zero. For arbitrary s choose first anchor 0.
def imap(s):
 out={}
 for Tidx,T in enumerate(PERMS):
  for a in s:
   key=tuple(sorted(T[x^a] for x in s))
   # map key back to original via T^{-1} + a
   perm=G[Tidx]; inv=tuple(perm.index(i) for i in range(6)); back=G.index(inv)
   out[key]=(back,a)
 return out
ban3={}
for i,s in enumerate(bans3):
 for key,(perm,a) in imap(s).items():ban3[key]=(i,perm,a)
ban7={}
for i,s in enumerate(bans7):
 for key,(perm,a) in imap(s).items():ban7[key]=(i,perm,a)
print('ban7 orbit keys',len(ban7),flush=True)
states=[[(0,)]]
allroutes=[]
for k in range(1,7):
 t0=time.time(); nextstates=[]; lookup={}; routes=[]
 for si,s in enumerate(states[-1]):
  row=[]
  for x in range(64):
   u=tuple(sorted(s+(x,)))
   chk=check(u)
   if chk: row.append(chk); continue
   matched=False
   for t in I.combinations(u,3):
    anchor=t[0]; key=tuple(sorted(y^anchor for y in t))
    if key in ban3:
     b,p,a=ban3[key]; d=PERMS[p][anchor]^a
     row.append((4,b,p,d)); matched=True;break
   if matched:continue
   if k==6:
    if u in ban7:
     b,p,a=ban7[u];row.append((5,b,p,a));continue
    row.append((9,u));print('UNROUTED',u,flush=True);continue
   if u not in lookup:
    st=len(nextstates);nextstates.append(u)
    for key,(perm,a) in imap(u).items(): lookup.setdefault(key,(st,perm,a))
   st,p,a=lookup[u];row.append((6,st,p,a))
  routes.append(row)
 allroutes.append(routes);states.append(nextstates)
 print('k',k,'states',len(states[-2]),'next',len(nextstates),'route counts',collections.Counter(x[0] for r in routes for x in r),'elapsed',time.time()-t0,flush=True)
json.dump({'states':states,'routes':allroutes,'bans3':bans3,'bans7':bans7,'perms':G},open('cover.json','w'))
