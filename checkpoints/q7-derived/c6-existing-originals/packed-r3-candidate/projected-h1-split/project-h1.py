import json,hashlib,array,collections,time,sys
from pathlib import Path
P=Path('R7-compact');meta=json.loads((P/'meta.json').read_text());N=meta['nodes'];base=meta['base']
targets=json.loads('[{"k": "pair6_common411_r3_h1", "index": 0, "target": [4, 32, 40, -56, -63, -64, 66, 67, 80, 88, 92, -96, -97, -112, 114, 120, -124, -126, 127], "best_mask": "44328426493503924516422500365098821853498579369156095995372924638358293971200", "packed_word": 102090218006732679851279382669469133731510428610747356825124872}, {"k": "pair6_common411_r3_h1", "index": 1, "target": [4, 5, 9, -12, 17, 28, -32, 33, 35, -36, -39, 40, -42, -43, 44, 48, -62, 63, -64, 76, 80, 88, -90, 92, -96, -97, 104, -112, 116, -120, -124, -127, 128], "best_mask": "174596300202937034244565387810055061475172546111963867250847284285702276384000", "packed_word": 2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304}, {"k": "pair6_common411_r3_h1", "index": 2, "target": [4, -12, 15, 16, 24, 30, -32, -38, 40, -42, 44, 56, 60, 76, 80, 86, 88, 92, 95, -96, -97, 109, -120, -124, -126, 128], "best_mask": "131174259783698058627962316282063981867384377878431451440683007963540660158720", "packed_word": 15548854365574325763698851885310453185865078665601888367882480391004207051523351431176}, {"k": "pair6_common411_r3_h1", "index": 3, "target": [4, -12, 16, -32, 34, 35, -36, 40, -42, -43, 44, 52, -64, 76, 92, -97, 104, -112, 116, -120, -124, -126, -127], "best_mask": "73278222120285363236383411683165243042660857806773687451806710393284581130496", "packed_word": 1803057496749367575745481244338017829200383256967360479001190537814863824904}, {"k": "pair6_common411_r3_h1", "index": 4, "target": [4, 32, -63, 66, 67, -79, 80, 88, 92, -96, -97, 104, -112, 114, -120, -124, -126], "best_mask": "15382171031240065420998667712668877368977426364935323499283374256889738035456", "packed_word": 24244236490998733803790410208548933523811846388342456328}, {"k": "pair6_common411_r3_h1", "index": 5, "target": [-38, 40, 44, 79, 80, 88, 92, -96, -97, 104, -112, -120, -124, -126, 127], "best_mask": "44330192909209967602481177249803237503255375486464997076550805575491769073664", "packed_word": 5803157023750564986029780100651979873248407093325}, {"k": "pair6_common411_r3_h1", "index": 6, "target": [4, 5, 9, -12, 66, 67, 69, 73, -88, -97, -112, -124], "best_mask": "904625751086426161264933354750548379589070484722960675544860433489754064128", "packed_word": 662247732249915130834586356385012797448}]')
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
json.dump(report,open('h1-projections-audit.json','w'),indent=2)
