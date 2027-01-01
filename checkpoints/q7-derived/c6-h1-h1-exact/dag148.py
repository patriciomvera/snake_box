"""Offline measurement only. Run in authorized archive directory with argument G7 or G11.
Requires the exact private chain, root and cache files whose digests are pinned alongside.
Does not call Lean or SAT. No proof status changes.
"""
from pathlib import Path
import sys,json,pickle,hashlib
from array import array
g=sys.argv[1]
H=lambda s:hashlib.sha256(Path(s).read_bytes()).hexdigest()
import bisect
from collections import Counter
base=Path(__file__).resolve().parent
record=json.loads((base/'DAG-148.json').read_text())[g]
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
def live(a,b,out,aliases=None):
 need=set(out if aliases is None else (aliases[x] for x in out))
 ops=0;refs=0
 for i in range(b-1,a-1,-1):
  if i in need:
   rr=row(i);assert max(rr)<i
   ops+=len(rr)-1
   refs+=sum(x<a for x in rr)
   need.update(rr if aliases is None else (aliases[x] for x in rr))
 ext={x for x in need if x<a}
 return dict(rows=len(need)-len(ext),ops=ops,inputUses=refs,distinctInputs=len(ext)),need
whole,ws=live(B,len(masks),[len(masks)-1])
ranges=record['intervals']
starts.append(u)
def shape(a,b):
 seeds={j for k in range(a,b)for j in t[starts[k-B]+1:starts[k-B+1]]if j<a}
 return len(seeds)+b-a,starts[b-B]-starts[a-B]-2*(b-a)
def plan(a,b,cap):
 n,c=shape(a,b)
 if n<=4096 and c<=cap:return 1
 m=B+bisect.bisect_left(starts,(starts[a-B]+starts[b-B])//2,a-B+1,b-B)
 assert a<m<b
 return plan(a,m,cap)+plan(m,b,cap)

def greedy(a,b,capacity):
 # Maximal prefix with initial distinct seed slots and one fresh slot per chain.
 start=a;parts=0;seeds=set();copies=0
 for i in range(a,b):
  incoming={j for j in row(i) if j<start}
  seeds.update(incoming)
  if len(seeds)+i+1-start>capacity:
   assert i>start
   parts+=1;start=i;seeds=set(row(i))
   assert len(seeds)+1<=capacity
 return parts+1
def stats(a,b):
 rows=sorted(tuple(row(i)) for i in range(a,b))
 prev=();reuse=0;longest=0;shared=0
 for r in rows:
  n=0
  for u,v in zip(r,prev):
   if u!=v:break
   n+=1
  if n>1:reuse+=n-1;shared+=1;longest=max(longest,n-1)
  prev=r
 del rows
 # Peak fresh results needed inside interval, if inherited reads are external
 # and outgoing entries can be discharged on write. No implementation implied.
 death={}
 for i in range(a,b):
  for j in row(i):
   if j>=a:death[j]=i
 ends=Counter(death.values())
 peak=current=0
 for i in range(a,b):
  peak=max(peak,current+1)
  current+=int(i in death)-ends[i]
 assert current==0
 return dict(sharedPrefixOps=reuse,chainsSharingPrefix=shared,longestSharedOps=longest,peakLocalLive=peak,greedy4096=greedy(a,b,4096),greedy32768=greedy(a,b,32768))
ans=dict(whole=whole,B=B,files={k:H(g+'.'+k) for k in ['cache','roots','chains']},intervals=[])
hi=len(masks)
for x in ranges:
 a,b=x['lo'],x['hi'];assert b==hi
 hi=a
 outs={i for i in range(a,b) if last[i]>=b or i==len(masks)-1}
 assert 'outputs' not in x or len(outs)==x['outputs']
 intact,need=live(a,b,outs)
 prev={};alias={}
 for j in sorted(need):alias[j]=prev.setdefault(masks[j],j)
 compact,_=live(a,b,outs,alias)
 ext={i for i in need if i<a}
 d={masks[i] for i in ext}
 fresh={masks[i] for i in need if i>=a}
 glob={i for i in range(a,b) if i in ws}
 assert glob<=need
 assert sum(t[starts[i-B]]-1 for i in range(a,b))==x['ops']
 assert shape(a,b)==(x['slots'],x['ops'])
 assert plan(a,b,10**9)==x['slotsOnly'] and plan(a,b,11175)==x['ops11175']
 y=dict(outputsExact=len(outs),rows=b-a,live=intact,globalLiveRows=len(glob),globalLiveOps=sum(t[starts[i-B]]-1 for i in glob),inheritedMasks=len(d),newMasks=len(fresh-d),equalInherited=len(fresh&d),earliestEqualMask=compact,**stats(a,b))
 assert all(x[k]==v for k,v in y.items() if k in x)
 ans['intervals'].append(dict(x,**y))
assert whole==record['whole'] and B==record['B']
for key,value in record['sums'].items():
 measured=sum((x['ops']-x['earliestEqualMask']['ops']) if key=='equalSavings' else x[key] for x in ans['intervals'])
 assert value==measured
print(g,record['sums'])