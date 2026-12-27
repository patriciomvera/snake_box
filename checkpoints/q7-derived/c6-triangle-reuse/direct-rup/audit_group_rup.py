"""Independent exact positive LRAT/RUP audit of every archived group row.
No Lean, no solver, and no search. This is supplemental numerical certificate
validation, not a kernel verdict. Every used clause is justified under negation
of its exact target, including active reference checks.
"""
from pathlib import Path
import sys,time,hashlib
from compact_G_graph import mask
def run(g):
 d=Path('private')/g
 for l in (d/'hashes').read_text().splitlines():
  dig,name=l.split(maxsplit=1)
  with open(d/name.strip(),'rb')as f:assert hashlib.file_digest(f,'sha256').hexdigest()==dig
 with (d/'p.cnf').open()as f:
  _,_,num,count=f.readline().split();m=int(count);v=int(num)
  live={i:mask(map(int,l.split()[:-1]))for i,l in enumerate(f,1)}
 assert len(live)==m
 adds=refs=0;last=m;goal=False;st=time.monotonic();maxlive=m
 with (d/'p.lrat').open()as f:
  for line in f:
   a=line.split();idx=int(a[0])
   if a[1]=='d':
    for u in map(int,a[2:-1]):live.pop(u,None)
    continue
   assert idx>last;last=idx
   k=a.index('0');target=mask(map(int,a[1:k]));ass=target
   assert target.bit_length()<=2*v+2 and a[-1]=='0'
   hints=list(map(int,a[k+1:-1]));assert hints and min(hints)>0 and max(hints)<idx
   for u in hints:
    c=live[u]
    delta=c&~ass
    if delta==0:break
    assert delta.bit_count()==1,(g,idx,u,delta.bit_count())
    q=delta.bit_length()-1;ass |= 1<<(q^1)
   else:raise ValueError((g,idx,'RUP did not reach contradiction'))
   live[idx]=target
   adds+=1;refs+=len(hints);maxlive=max(maxlive,len(live))
   if target==0:goal=True
 assert goal
 print(g,'ALL LRAT additions',adds,'ordered hints',refs,'max live',maxlive,'empty target reached','seconds',round(time.monotonic()-st,3),flush=True)
if __name__=='__main__':
 for g in sys.argv[1:]:run(g)
