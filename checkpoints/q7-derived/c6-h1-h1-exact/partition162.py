from pathlib import Path
import sys,json,pickle,hashlib
from array import array
g=sys.argv[1]
H=lambda s:hashlib.sha256(Path(s).read_bytes()).hexdigest()
record=json.loads((Path(__file__).resolve().parent/'DAG-148.json').read_text())[g]
assert all(H(g+'.'+k)==v for k,v in record['files'].items())
masks,last=pickle.loads(Path(g+'.cache').read_bytes())
B=len(json.loads(Path(g+'.roots').read_text()))
t=array('I');t.frombytes(Path(g+'.chains').read_bytes())
u=0;starts=[]
while u<len(t):
 starts.append(u);u+=t[u]+1
assert u==len(t) and len(starts)+B==len(masks) and masks[-1]==0
def row(i):
 p=starts[i-B];return t[p+1:p+1+t[p]]
import bisect
starts.append(u)
def split(x,seedMax,outputsMax):
 a,b=x['lo'],x['hi']
 r=[]
 while a<b:
  end=min(b,B+bisect.bisect_right(starts,starts[a-B]+24867,a-B+1,b-B+1)-1)
  assert end>a
  seeds=set()
  for i in range(a,end):
   seeds.update(y for y in row(i) if y<a)
   if starts[i+1-B]-starts[a-B]-2*(i+1-a)>22611 or len(seeds)>seedMax or len(seeds)+i+1-a>2419:
    end=i;break
  assert end>a
  while True:
   outputs=[k for k in range(a,end) if last[k]>=end or k==len(masks)-1]
   if len(outputs)<=outputsMax:break
   end=outputs[outputsMax]
  ext={y for i in range(a,end) for y in row(i) if y<a}
  assert end>a
  ops=starts[end-B]-starts[a-B]-2*(end-a)
  r.append([a,end,ops,len(ext),len(outputs)])
  a=end
 assert sum(y[2] for y in r)==x['ops']
 return r
for x in record['intervals'][:2]:
 for limits in [(1291,256),(2419,2419)]:
  r=split(x,*limits)
  print(json.dumps(dict(donor=g,depth=x['depth'],limits=limits,windows=len(r),inputs=sum(y[3] for y in r),outputs=sum(y[4] for y in r),ops=sum(y[2] for y in r),medianByOps=sorted(r,key=lambda y:y[2])[len(r)//2],biggest=max(r,key=lambda y:y[2]),partitionSHA=hashlib.sha256(json.dumps(r).encode()).hexdigest())))
