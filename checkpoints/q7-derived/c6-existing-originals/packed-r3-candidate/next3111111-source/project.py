import json,hashlib,array,collections,time,sys
from pathlib import Path
P=Path('R7-compact');meta=json.loads((P/'meta.json').read_text());N=meta['nodes'];base=meta['base']
targets=[{'k': 'pair6_delivery241111311111111', 'index': 0, 'target': [-42, -96, -76, -97], 'best_mask': '50216813883104864092227963064709797616574439516803338076160'}, {'k': 'pair6_delivery241111311111112', 'index': 0, 'target': [-42, 96, -76, -97], 'best_mask': '50216813883104864092227963064709797616574439516803338076160'}, {'k': 'pair6_delivery241111311111121', 'index': 0, 'target': [42, -27, -76, -97], 'best_mask': '50216813883104864092227963064709797616574439516803338076160'}, {'k': 'pair6_delivery241111311111122', 'index': 0, 'target': [42, 27, -76, -97], 'best_mask': '50216813883104864092227963064709797616574439516803338076160'}, {'k': 'pair6_delivery24111131111113', 'index': 0, 'target': [-42, 76, -97, 124], 'best_mask': '452312848583266438590138043283633250738151263261489782097974743243186765824'}, {'k': 'pair6_delivery241111311111141', 'index': 0, 'target': [42, 76, -120, -97, 124], 'best_mask': '452312848583266438590138043283633250738151263261489782097974743243186765824'}, {'k': 'pair6_delivery241111311111142', 'index': 0, 'target': [42, 76, 120, -97, 124], 'best_mask': '452312848583266438590138043283633250738151263261489782097974743243186765824'}]
def mask(xs):return sum(1<<(2*abs(x)+(x<0))for x in set(xs))
left,right,pivot=(array.array('I')for _ in range(3))
for a,k in [(left,'left'),(right,'right'),(pivot,'pivot')]:
 with (P/k).open('rb') as f:a.fromfile(f,N)
 assert hashlib.file_digest((P/k).open('rb'),'sha256').hexdigest()==meta['sha256'][k]
with open('exactR7.cnf')as f:
 n,b=map(int,next(f).split()[2:]);mm=[0]+[mask(map(int,l.split()[:-1]))for l in f]
assert len(mm)==base==b+1
desired={int(x['best_mask']) for x in targets};found={}
for i,m in enumerate(mm):
 if m in desired and m not in found:found[m]=i
start=time.monotonic()
for i in range(base,N):
 a,b,k=left[i],right[i],pivot[i]
 u,v=mm[a],mm[b];p=1<<(2*k);q=p<<1
 if not(u&p and v&q):
  if u&q and v&p: u,v=v,u
  else:raise ValueError((i,a,b,k,u,v))
 z=(u^p)|(v^q);mm.append(z)
 if z in desired and z not in found:
  found[z]=i
  print('MATCH',i,len(found),len(desired),flush=True)
  if len(found)==len(desired):break
assert desired==set(found),set(desired)-set(found)
print('Scanned',len(mm),'nodes',time.monotonic()-start,'secs',flush=True)
def restrict(target,tc):
 false=mask(tc); true=mask([-x for x in tc])
 assert not(mm[target]&~false)
 # True bits satisfy clause; false bits may be removed under the exact negated target premises.
 need=set();todo=[target]
 orientation={}
 while todo:
  i=todo.pop()
  if i in need:continue
  need.add(i)
  assert not(mm[i]&true),(i,'satisfied used')
  if i<base:continue
  a,b,k=left[i],right[i],pivot[i];p=1<<(2*k);q=p<<1
  if not(mm[a]&p and mm[b]&q):a,b=b,a
  assert mm[a]&p and mm[b]&q
  if false&p: # positive literal false, negative true: keep positive antecedent only
   orientation[i]=(a,0,k);todo.append(a)
  elif false&q: # negative false, positive true: keep negative antecedent only
   orientation[i]=(b,0,k);todo.append(b)
  else:
   orientation[i]=(a,b,k);todo.extend((a,b))
 # Assigned pivot bypass gives subset. Further exact no-pivot subsumption using already-existing antecedent.
 rep={};masks={};ops={};roots={}
 for i in sorted(need):
  want=mm[i]&~false
  if i<base:rep[i]=i;masks[i]=want;roots[i]=want;continue
  a,b,k=orientation[i];a=rep[a];x=masks[a]
  if not b:
   assert x&~want==0;rep[i]=a;continue
  b=rep[b];y=masks[b];p=1<<(2*k);q=p<<1
  if x&~want==0:rep[i]=a;continue
  if y&~want==0:rep[i]=b;continue
  assert x&p and y&q,(i,a,b,k)
  z=(x^p)|(y^q)
  assert z&~want==0,(i,'resolvent not subset')
  rep[i]=i;masks[i]=z;ops[i]=(a,b,k)
 last=rep[target];assert masks[last]==0
 used=set();todo=[last]
 while todo:
  i=todo.pop()
  if i in used:continue
  used.add(i)
  if i in ops:todo.extend(ops[i][:2])
 rr={i:roots[i] for i in sorted(used)if i in roots};oo={i:ops[i]for i in sorted(used)if i in ops}
 assert len(rr)+len(oo)==len(used)
 # Independently replay the final projected graph from its physical root claims.
 m=dict(rr)
 for i,(a,b,k) in oo.items():
  p=1<<(2*k);q=p<<1;assert m[a]&p and m[b]&q
  m[i]=(m[a]^p)|(m[b]^q)
 assert m[last]==0
 # Peak live slots, no-op orientation audit (Store4 resolves lowest shared complement).
 count=collections.Counter(a for t in oo.values() for a in t[:2]);count[last]+=1
 EVEN=sum(1<<(2*j)for j in range(2133))
 live=set(rr);peak=len(live);bad=0
 for i,(a,b,k) in oo.items():
  x,y=m[a],m[b];p=1<<(2*k);q=p<<1
  both=(x&(y>>1))&EVEN
  both|=((x>>1)&y)&EVEN
  if both and (both&-both).bit_length()-1!=2*k:bad+=1
  for v in (a,b):
   count[v]-=1
   if count[v]==0:live.remove(v)
  live.add(i);peak=max(peak,len(live))
 return dict(target_original=target,final=last,roots=len(rr),resolutions=len(oo),maxlive=peak,lowest_pivot_mismatch=bad),rr,oo
report=[]
for t in targets:
 i=found[int(t['best_mask'])];q,rr,oo=restrict(i,t['target'])
 row={**t,**q};report.append(row)
 path=Path(f"projection-{t['k']}-{t['index']}.json")
 path.write_text(json.dumps(dict(info=row,roots=[[i,str(w)]for i,w in rr.items()],ops=[[i,*v]for i,v in oo.items()]),separators=(',',':')))
 print(row,'bytes',path.stat().st_size,flush=True)
json.dump(report,open('nine-projections-audit.json','w'),indent=2)
