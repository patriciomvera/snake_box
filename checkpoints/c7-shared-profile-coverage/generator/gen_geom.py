import json,itertools
j=json.load(open('cover.json'))
st=[x for l in j['states'] for x in l]; starts=list(itertools.accumulate([0]+[len(x) for x in j['states']]))
bs=j['bans3']+j['bans7'][:-1]
perm=j['perms']; inv=[tuple(p.index(i) for i in range(6)) for p in perm]
enc=lambda p:sum(x*6**i for i,x in enumerate(p))
data=[]
for g,rows in enumerate(j['routes']):
 for si,rs in enumerate(rows):
  s=j['states'][g][si]
  row=[]
  for x,r in enumerate(rs):
   l=sorted(s+[x])
   tp=r[0]
   if tp in [0,1]:code=tp
   elif tp==2: code=2+sum(1<<i for i,y in enumerate(l) if y in r[1])
   elif tp in [4,5,6]:
    b,p,v=r[1:]
    # l was sorted only for checking, use x::s in Lean and recalc mask below
    dest=starts[g+1]+b if tp==6 else len(st)+(b if tp==4 else 2+b)
    code=256+(dest*720+p)*64+v
   else:raise ValueError(r)
   if tp==2: code=2+sum(1<<i for i,y in enumerate([x]+s) if y in r[1])
   row.append(code)
  data.append(row)
def fmt(l): return '['+','.join(map(str,l))+']'
def arr(l): return '#['+','.join(map(str,l))+']'
with open('GeometryData.lean','w') as f:
 f.write('import Lean\nnamespace SevenCover\n')
 f.write('def stateCount : Nat := '+str(len(st))+'\n')
 f.write('def stateData : Array (List Nat) := #[\n'+',\n'.join(fmt(s) for s in st)+'\n]\n')
 f.write('def archiveData : Array (List Nat) := #[\n'+',\n'.join(fmt(s) for s in bs)+'\n]\n')
 f.write('def permData : Array (Nat × Nat) := #[\n'+',\n'.join('(%d,%d)'%(enc(p),enc(t)) for p,t in zip(perm,inv))+'\n]\n')
 f.write('def routeData : Array (Array Nat) := #[\n'+',\n'.join(arr(r) for r in data)+'\n]\nend SevenCover\n')
 print('stateCount',len(st),'archives',len(bs),'rows',len(data))
