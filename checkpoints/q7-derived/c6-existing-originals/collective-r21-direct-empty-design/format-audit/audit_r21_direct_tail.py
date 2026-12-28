#!/usr/bin/env python3
"""Read-only exact direct R21 tail/cut and earlier-bank dependency audit.
Usage: audit_r21_direct_tail.py path/to/Q7-C6-R21-compact-recovery.tar.zst path/to/Q7-six-R21-regenerated-LRAT.tar.zst
Requires numpy for exact per-output masks. No SAT or Lean.
"""
from array import array
from pathlib import Path
import subprocess,hashlib,json,sys
import numpy as np
arch,raw=sys.argv[1:]
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
assert sha(arch)=='a3ecf5012650776369a5449fc1857ff0398f2f0e475cee58df1422c3312fcaa2'
assert sha(raw)=='0d4f18bf5161835e5c88a654ca0c024ffce88cf5961f468b9f6d790bd6f4b9ab'
extract=lambda a,f:subprocess.check_output(['tar','--zstd','-xOf',a,f])
m=json.loads(extract(arch,'R21-compact/meta.json'));base,N,goal=m['base'],m['nodes'],m['goal'];assert (N,base,goal)==(5988261,53916,5988260)
a=[]
pins={'left':'f69f9a30abfda0b9b42fdd99d80f62318ccf380621724c5ae99a2fdcf3039c08','right':'f09b7040077c1ca1f49d83e047e21d58c4494b28658fa246715fb2c0fb762718','pivot':'18932c06bc9c9e78c258c1eac2f6b07c9684130df968c1c41ab79193566b935e'}
for k in ['left','right','pivot']:
 b=extract(arch,'R21-compact/'+k);assert hashlib.sha256(b).hexdigest()==m['sha256'][k]==pins[k];v=array('I');v.frombytes(b);assert len(v)==N;a.append(v)
L,R,P=a;del b
cnf=extract(raw,'exactR21.cnf');assert hashlib.sha256(cnf).hexdigest()=='9acab414dc84257b2dd05387e2055fff0763e8468bb1d0f16657e0961ac68a62'
proc=subprocess.Popen(['tar','--zstd','-xOf',raw,'exactR21.lrat'],stdout=subprocess.PIPE);h=hashlib.file_digest(proc.stdout,'sha256').hexdigest();assert proc.wait()==0 and h=='c8ae80fd718fab5a4f491f61fc8ea2fa4bf3caf7804e58d61001a7242488c91a'
def cut(t):
 bank=set();suffix=set();todo=[goal]
 while todo:
  i=todo.pop()
  if i<=t:bank.add(i);continue
  if i in suffix:continue
  assert i>=base;suffix.add(i);todo.extend((L[i],R[i]))
 return sorted(i for i in bank if i>=base),sorted(i for i in bank if i<base),len(suffix)
deltas=[5,10,20,40,60,80,100,150,250,400,600,800,1000,1500,2000,3000,5000,10000,20000,50000,100000,500000,1000000]
rows=[]
for delta in deltas:
 l,r,s=cut(goal-delta);rows.append(dict(cut=goal-delta,delta=delta,learned_ids=l,root_ids=r,suffix=s))
def mask(s):return sum(1<<(2*abs(x)+(x<0))for x in set(s))
lines=cnf.splitlines();n,k=map(int,lines[0].split()[2:]);mm=[0]+[mask(map(int,l.split()[:-1]))for l in lines[1:]];assert len(mm)==base
for i in range(base,goal+1):
 l,r,k=L[i],R[i],P[i];u,v=mm[l],mm[r];x=1<<(2*k);y=x<<1
 if not(u&x and v&y):assert u&y and v&x;u,v=v,u
 mm.append((u^x)|(v^y))
assert mm[goal]==0
def ls(v):
 out=[]
 while v:
  k=(v&-v).bit_length()-1;v^=1<<k;out.append(-(k//2)if k%2 else k//2)
 return out
report=[]
for q in rows:
 l=[ls(mm[i])for i in q['learned_ids']];r=[ls(mm[i])for i in q['root_ids']];allc=l+r
 encode=lambda a:'['+','.join('['+','.join(map(str,c))+']'for c in a)+']'
 # Exact original R21 compact physical premise count 839 + newline/membership
 # syntax and list contents, using same template as accepted direct R7.
 hlen=lambda a:839+1+len(' ∀ c∈('+encode(a)+':List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs')
 report.append(dict(cut=q['cut'],delta=q['delta'],suffix=q['suffix'],learned=len(l),roots=len(r),maxvar=max(abs(x)for c in allc for x in c),one_learned_H_chars=hlen(l),two_learned_H_chars=[hlen(l[:len(l)//2]),hlen(l[len(l)//2:])],root_H_chars=hlen(r)))
del mm
q=next(x for x in rows if x['delta']==100);ids=q['learned_ids'];assert len(ids)==70
uses=[array('Q',[0])*N for _ in range(2)]
for j,i in enumerate(ids):uses[j//64][i]|=1<<(j%64)
union=0
for i in range(N-1,base-1,-1):
 x,y=uses[0][i],uses[1][i]
 if not(x or y):continue
 union+=1
 for a,v in ((uses[0],x),(uses[1],y)):
  if v:a[L[i]]|=v;a[R[i]]|=v
ads=[np.frombuffer(x,dtype=np.uint64)for x in uses];individual=[]
for j,i in enumerate(ids):
 bit=np.uint64(1)<<np.uint64(j%64);v=ads[j//64]
 individual.append([i,int(np.count_nonzero(v[base:]&bit)),int(np.count_nonzero(v[1:base]&bit))])
mask=[0,0]
for j,(i,n,r) in enumerate(individual):
 if n>1000000:mask[j//64]|=1<<(j%64)
common=int(np.count_nonzero(((ads[0][base:]&mask[0])==mask[0])&((ads[1][base:]&mask[1])==mask[1])))
print(json.dumps(dict(archive='R21',cuts=report,cut100=dict(union=union,individual=individual,small=sum(x[1]<100000 for x in individual),heavy=sum(x[1]>1000000 for x in individual),common_heavy=common,smallest_heavy=min(x[1]for x in individual if x[1]>1000000)),actual_original_root='pair6_delivery3',actual_original_source_sha='8068c94fa2f230a26ec690fe0b6cfa996ef160142ce40918cb7b3361125831ce',full_direct_rup=dict(adds=253271,ordered_hints=6307446,roots=7217),status='Graph audit only; no Lean or original acceptance.'),indent=2))
