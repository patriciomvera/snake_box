#!/usr/bin/env python3
"""Deterministic existing positive-LRAT -> chronological unique-pivot binary DAG.
No SAT, path search, new roots, or weakening. Each replacement is a subset
of the archived learned clause and every resolvent is independently checked."""
import array,zipfile,hashlib,json,sys,pathlib
p=pathlib.Path(__file__).resolve().parent
z=zipfile.ZipFile(p/'inputs/G9-inputs.zip')
raw=z.read('p.cnf');lr=z.read('p.lrat')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw)=='d00a9c8c52ffae7f895c9f22e61e1061b5ebdb0fa4f94908d713433f57ec9c5b'
assert sha(lr)=='c9f94ac02aa2d567564f028699bdf8ab0afe49d63f16a2cb1b9935def2321673'
ev=((1<<(2*2133))-1)//3
def mask(xs):
 r=0
 for l in xs:r|=1<<(2*abs(l)+(l<0))
 return r
def opp(m):return ((m&ev)<<1)|((m>>1)&ev)
C=[0]+[mask(map(int,l.split()[:-1])) for l in raw.decode().splitlines()[1:]]
base=len(C);D={i:i for i in range(1,base)}
L=array.array('I',[0])*base;R=array.array('I',[0])*base;P=array.array('I',[0])*base
adds=0;taut=0;hints=0
for line in lr.decode().splitlines():
 s=line.split()
 if s[1]=='d':continue
 a=int(s[0]);j=s.index('0');target=mask(map(int,s[1:j]));hh=list(map(int,s[j+1:-1]));assert all(k>0 for k in hh)
 if target&opp(target):taut+=1;continue
 T=opp(target);F=target;units=[];conf=None
 for h in hh:
  if h not in D: continue
  i=D[h];cl=C[i]
  if cl&T:continue
  todo=cl&~F
  if not todo:conf=i;break
  assert todo&(todo-1)==0,(a,h)
  T|=todo;F|=opp(todo);units.append((todo,i))
 assert conf is not None,a
 for x,i in reversed(units):
  y=opp(x)
  if not (y&C[conf]):continue
  l,r=(i,conf) if x&ev else (conf,i)
  u=C[l];v=C[r];pivot=(x.bit_length()-1)//2
  xb=1<<(2*pivot);yb=xb<<1
  assert u&xb and v&yb and opp(u)&v==yb
  out=(u^xb)|(v^yb);assert not(out&opp(out))
  C.append(out);L.append(l);R.append(r);P.append(pivot);conf=len(C)-1
 assert C[conf]&~target==0,a
 D[a]=conf;adds+=1;hints+=len(hh)
 if target==0:goal=conf;break
assert C[goal]==0
marked=bytearray(len(C));last=array.array('I',[0])*len(C);marked[goal]=1;last[goal]=goal+1
for i in range(goal,base-1,-1):
 if marked[i]:
  l,r=L[i],R[i];marked[l]=marked[r]=1
  if not last[l]:last[l]=i
  if not last[r]:last[r]=i
roots={i:C[i] for i in range(1,base)if marked[i]}
ids=array.array('I',(i for i in range(base,goal+1)if marked[i]))
assert len(ids)>0 and len(roots)>0
meta={'base':base,'nodes':len(C),'goal':goal,'reachable_roots':len(roots),'exact_ops':len(ids),'all_ops':len(C)-base,'archived_adds':adds,'archived_hints':hints,'tautologies':taut,'cnf_sha256':sha(raw),'lrat_sha256':sha(lr),'root_mask_sha256':sha(json.dumps([[i,hex(m)]for i,m in roots.items()],separators=(',',':')).encode()),'dag_sha256':sha(L.tobytes()+R.tobytes()+P.tobytes()),'unique_pivots':True,'goal_empty':True}
if __name__=='__main__':
 print(json.dumps(meta,indent=2))
