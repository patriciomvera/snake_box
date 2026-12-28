"""Count exact packed program text and screen for whole-parent reuse, public manifests only."""
import json,sys,gzip,re,hashlib
from pathlib import Path
from collections import Counter
digest=lambda b:hashlib.sha256(b).hexdigest()
base=Path(sys.argv[1])
index=json.load(open(sys.argv[2]))
for g in ['42422442','42422443','42422444']:
 pkg=base/g/'package'
 assert digest((pkg/'SHA256SUMS').read_bytes())==index['packages'][g]['checksums']
 pins={p:h for h,p in (l.split()for l in (pkg/'SHA256SUMS').read_text().splitlines())}
 assert digest((pkg/'manifest.json').read_bytes())==pins['manifest.json']
 m=json.loads((pkg/'manifest.json').read_bytes())
 for j in range(1,m[g]['subgoals']+1):
  r=g+str(j);seen=set();stores=set();groups=set();c=Counter();sizes={}
  for k in sorted((k for k in m if k.startswith(r)),reverse=True):
   v=m[k]
   if v['subgoals']:
    sizes[k]=sum(sizes[k+str(i+1)] for i in range(v['subgoals']))
    c['reductions']+=1;c['over_cap_programs_only']+=int(sizes[k]>524288)
    continue
   q=base/g/'out'/(k+'.lean.gz')
   b=gzip.decompress(q.read_bytes()) if q.exists() else (pkg/v['file']).read_bytes()
   assert digest(b)==pins[v['file']]==v['sha256']==index['nodes'][k][1]
   c['source_bytes']+=len(b);c['proofs']+=1;c['projected_resolutions']+=v['resolutions'] or 0
   s=b.find(b'private def p');sizes[k]=0
   if s<0:continue
   p=b[s:b.index(b'\n',s)].split(b' := ',1)[1]
   a=b.index(b'private def s');st=b[a:b.index(b'\n',a)].split(b' := ',1)[1]
   c['programs']+=1;c['program_bytes']+=len(p);sizes[k]=len(p)
   seen.add(digest(p));stores.add(digest(st+p))
   for part in p.split(b'packedGroup ')[1:]:
    x=part.split(b')',1)[0];h=hashlib.sha256(x).digest()
    c['packed_groups']+=1;c['group_bytes']+=len(x)
    if h not in groups:c['unique_group_bytes']+=len(x);groups.add(h)
  print(json.dumps(dict(root=r,unique_programs=len(seen),unique_store_programs=len(stores),unique_groups=len(groups),**c)),flush=True)
