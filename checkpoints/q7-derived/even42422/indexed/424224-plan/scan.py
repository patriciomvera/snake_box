"""Measure shared physical clauses in the eight public donor packages. No solver or proof dispatch."""
import json,hashlib,gzip,re,sys,collections
from pathlib import Path
base=Path(sys.argv[1])
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(f,h):
 b=f.read_bytes();assert sha(b)==h;return json.loads(b)
idx=read(Path(sys.argv[2]),'4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450')
n=idx['nodes']
for g in ['42422442','42422443','42422444']:
 path=base/g/'package'
 sums=(path/'SHA256SUMS').read_bytes();assert sha(sums)==idx['packages'][g]['checksums']
 pins={p:h for h,p in (s.split(None,1) for s in sums.decode().splitlines())}
 m=read(path/'manifest.json',pins['manifest.json'])
 assert set(m)=={k for k in n if k.startswith(g)}
 for j in range(n[g][3]):
  r=g+str(j+1);counts=collections.Counter();util=collections.Counter();expr={};ports=None;cnt=collections.Counter();sig=set()
  for k in sorted(x for x in m if x.startswith(r)):
   v=m[k];q=base/g/'out'/(k+'.lean.gz')
   b=gzip.decompress(q.read_bytes()) if q.exists() else (path/v['file']).read_bytes()
   assert sha(b)==pins[v['file']]==n[k][1] and len(b)<=524288
   assert n[k][2]==sha(bytes.fromhex(n[k[:-1]][2]+n[k][1]))
   assert v['subgoals']==n[k][3]
   if v['subgoals']:
    cnt['joins']+=1
    if k==r:cnt['ancestor_bytes']=len(b)
    continue
   cnt['proofs']+=1;cnt['bytes']+=len(b);cnt['resolutions']+=v['resolutions'] or 0
   if b'  have good : Claims4' not in b:cnt['other']+=1;continue
   head,tail=b.split(b'  have good : Claims4')
   p=json.loads(re.search(rb'def ports : List Nat := (\[.*\])',head)[1])
   if ports is None:ports=p
   assert p==ports
   sig.add(sha(b'\n'.join(re.findall(rb'(?m)^(?:def (?:slot|pin|ports|pos|neg|goodNs) |theorem R |.*upC \(x s : Nat\)).*',head))))
   allowed={str(1+x+64*s).encode() for x in p for s in range(2)}
   calls=collections.Counter((i,z)for i,z,jj in re.findall(rb'\(R u(\d+) Z(\d+) (\d+)\)',tail) if i==jj and i in allowed)
   for (i,z),mult in calls.items():
    a=b'  have Z'+z+b' := (m.upC '
    t=head.find(a)
    if t<0:continue
    arg=head[t+len(a):head.index(b'\n',t)].split(b' (by decide)')[0].replace(b', ',b',')
    assert b'  have u'+i+b' := ' in head
    key=i.decode()+' '+arg.decode()
    counts[key]+=1;util[key]+=mult
  selected={k:[v,util[k]] for k,v in counts.items() if v>=4}
  print(json.dumps(dict(root=r,ports=ports,stats=cnt,signatures=sorted(sig),common_pairs=len(selected),applications=sum(v[1] for v in selected.values()),pair_map_sha256=sha(json.dumps(selected,sort_keys=True).encode()),pairs=selected),sort_keys=True),flush=True)
