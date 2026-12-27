import gzip, hashlib,sys, json,time
from pathlib import Path
from array import array
def mask(ls):return sum(1<<(2*abs(x)+(x<0)) for x in set(ls))
def chk(group):
 p=Path(group);c=p/'subset.cnf';t=p/'subset.lrat.gz'
 assert 'exit=20' in (p/'subset.log').read_text()
 with c.open() as f:
  _,_,n,m=next(f).split(); n,m=int(n),int(m)
  cs={i:mask(map(int,l.split()[:-1])) for i,l in enumerate(f,1)}
 assert len(cs)==m
 even=sum(1<<(2*i) for i in range(n+1)); odd=even<<1
 def neg(x):return ((x&even)<<1)|((x&odd)>>1)
 count=deletion=units=0; last=-1;goal=None
 start=time.time()
 with gzip.open(t,'rt') as f:
  for row in f:
   a=row.split()
   i=int(a[0]);assert i>=last;last=i
   if a[1]=='d':
    for x in map(int,a[2:-1]):
     assert x in cs,(group,i,x);del cs[x]
    deletion+=1;continue
   j=a.index('0');target=mask(map(int,a[1:j]))
   assert i not in cs and not target&neg(target)
   u=target; refs=list(map(int,a[j+1:-1])); assert refs and min(refs)>0
   for k,x in enumerate(refs):
    v=cs[x]&~u
    if v==0:
     break
    assert v.bit_count()==1,(group,i,x,k,v.bit_count())
    u|=neg(v);units+=1
   else:raise ValueError((group,i,'no conflict'))
   cs[i]=target;count+=1
   if target==0:goal=i
 assert goal is not None
 d={'group':group,'cnf_sha256':hashlib.sha256(c.read_bytes()).hexdigest(),'lrat_gz_sha256':hashlib.sha256(t.read_bytes()).hexdigest(),'root_count':m,'rup_additions':count,'deletions':deletion,'unit_propagations':units,'empty_clause_id':goal,'seconds':round(time.time()-start,2)}
 (p/'verified-rup.json').write_text(json.dumps(d,indent=2)+'\n'); print(json.dumps(d),flush=True)
if __name__=='__main__':
 for g in sys.argv[1:]:chk(g)
