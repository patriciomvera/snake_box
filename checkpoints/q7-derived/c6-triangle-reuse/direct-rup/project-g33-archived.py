#!/usr/bin/env python3
"""Specialize already-recorded G33 LRAT by physical double-column support only.
No solver or branch enumeration. Replays root units, then precisely the archived
ordered positive hints under the exact fixed assignment; validates every step.
"""
import zipfile,sys,collections,json,hashlib
from pathlib import Path
z=zipfile.ZipFile('G33-inputs.zip'); raw=z.read('p.cnf'); roots={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate(raw.decode().splitlines()[1:],1)}; lr=z.read('p.lrat').decode().splitlines()
assert hashlib.sha256(raw).hexdigest()=='811087a7e79003dca94ea9ae8130b4c978bb1a875728795c73f42f7b9169b160'
assert hashlib.sha256(z.read('p.lrat')).hexdigest()=='edb1dab768da980b35319ad0f5dc911affca306f875462329e992bc8967829c5'
R=[0,40,48,33];pair=tuple(map(int,sys.argv[1:3])); assert pair in [(31,34),(31,38),(34,36)]
D=set(R+list(pair)); A={193+x:x in D for x in range(64)}
def val(l,a):return None if abs(l) not in a else a[abs(l)]==(l>0)
def proj(c,a):
 if any(val(l,a) is True for l in c):return None
 return tuple(l for l in c if val(l,a) is None)
units={193+x:('fixed-physical',x) for x in range(64)}
while True:
 old=len(A)
 for i,c in roots.items():
  d=proj(c,A)
  if d is None:continue
  if len(d)==0:print('Root contradiction',i);sys.exit(0)
  if len(d)==1:A[abs(d[0])]=d[0]>0;units[abs(d[0])]=i
 if len(A)==old:break
C={i:proj(c,A) for i,c in roots.items()};parents={};learned={};hints_count=0
for row in lr:
 q=row.split()
 if q[1]=='d':continue
 i=int(q[0]);k=q.index('0');c=tuple(map(int,q[1:k])); hints=list(map(int,q[k+1:-1]));assert all(h>0 for h in hints)
 d=proj(c,A);C[i]=d
 if d is None:continue
 a={abs(l):l<0 for l in d}; selected=[]; conflict=False
 if len(a)!=len(d): assert any(-l in d for l in d);continue
 for j in hints:
  e=C[j]
  if e is None:continue
  f=proj(e,a)
  if f is None:continue
  selected.append(j)
  if not f:conflict=True;break
  assert len(f)==1,(i,j,d,f)
  a[abs(f[0])]=f[0]>0
 assert conflict,(i,c,d,len(hints))
 learned[i]=d;parents[i]=selected;hints_count+=len(selected)
 if not d:
  last=i;break
else:raise Exception('No empty')
reachable={last}; stack=[last]
while stack:
 i=stack.pop()
 for x in parents.get(i,[]):
  if x not in reachable:reachable.add(x);stack.append(x)
Rids=sorted(set(roots)&reachable);Lids=sorted(set(learned)&reachable)
assert Lids[-1]==last
counts={'pair':pair,'root_assignments':len(A),'root_units':len(units),'all_projected_additions':len(learned),'reachable_roots':len(Rids),'reachable_additions':len(Lids),'reachable_hints':sum(len(parents[i]) for i in Lids),'literal_count':sum(len(C[i]) for i in reachable),'final':last}
print(json.dumps(counts,indent=2))
report={'metrics':counts,'units':[[v,A[v],units[v]] for v in A],'roots':[[i,roots[i],C[i]] for i in Rids],'adds':[[i,C[i],parents[i]] for i in Lids]}
Path('pair-'+str(pair[0])+'-'+str(pair[1])+'.json').write_text(json.dumps(report,separators=(',',':'))+'\n')

