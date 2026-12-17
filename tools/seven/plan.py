import itertools as it,json
from pathlib import Path
roots=json.loads(Path('../Squeeze7.lean').read_text().split('def reduced7')[1].split(':= ')[1].splitlines()[0])
db={};perm=list(it.permutations(range(6)))
maps=[[sum(((x>>v)&1)<<i for i,v in enumerate(q)) for x in range(64)] for q in perm]
def add(s,label):
 for q,m in zip(perm,maps):
  a=[m[x] for x in s]
  for v in a:db.setdefault(tuple(sorted(x^v for x in a)),(label,q,v))
def find(s):
 for k in (3,5,6,7):
  for a in it.combinations(s,k):
   t=a[0];b=tuple(sorted(x^t for x in a))
   if b in db:
    lab,q,v=db[b];return ('transfer',lab,q,v^t)
def cut(s):
 for k in range(3,len(s)+1):
  for a in it.combinations(s,k):
   if len({x.bit_count()%2 for x in a})==1 and len({x^(1<<i) for x in a for i in range(6)})>10+2*k:return ('cut',a)
 if len({x^(1<<i) for x in s for i in range(6)})>19+2*len(s):return ("joint",s)
def slots(r):return [x for x in range(64) if min((x^v).bit_count() for v in r)>1]
add([6,40,48],'A');add([0,3,63],'B')
out={}
for r in roots:
 n=str(r[1])+'a'+str(r[4]);l=[];rows={};keep=[]
 for x in slots(r):
  e=cut(r+[x]) or find(r+[x])
  if e:rows[x]=e
  else:l.append(x)
 pairs={}
 for x,y in it.combinations(l,2):
  if (x^y).bit_count()==1:continue
  s=r+[x,y];e=cut(s) or find(s)
  if not e:
   e=('self',x,y);keep.append([x,y]);add(s,(n,x,y))
  pairs[f'{x},{y}']=e
 print(n,len(l),len(pairs),len(keep),keep,flush=True)
 out[n]=dict(root=r,keep=keep,skip=l,rows=rows,pairs=pairs)
 add(r,n)
Path('plan.json').write_text(json.dumps(out))
