"""Exact conditioned certificate recovery, authorized separately from archived
trace reconstruction. No new path model: preserve the exact original selected
root clauses and append only units from the target's exact five crossing ports.
"""
import json,hashlib
from pathlib import Path
sets={'P127':[(0,12,48,7,20)],'P1221':[(0,12,48,21,24)],'P1231':[(0,12,48,31,20),(0,12,48,31,36)]}
def sha(b):return hashlib.sha256(b).hexdigest()
for g,Ds in sets.items():
 p=Path(g);old=(p/'subset.cnf').read_bytes()
 m=json.load(open(p/'subset-input-manifest.json'));assert sha(old)==m['subset_cnf_sha256']
 hdr,body=old.split(b'\n',1);a,b,n,count=hdr.decode().split();n,count=int(n),int(count)
 assert len(body.splitlines())==count
 for D in Ds:
  assert len(set(D))==5 and all(0<=x<64 for x in D)
  d=Path(g+'-exact-'+str(D[-1]));d.mkdir(exist_ok=True)
  units=[(281+x if x in D else -(281+x)) for x in range(64)]
  units += [x+o for x in D for o in (1,65)]
  assert len(set(map(abs,units)))==len(units)==74
  target=(f'p cnf {n} {count+len(units)}\n'.encode()+body+''.join(f'{v} 0\n' for v in units).encode())
  (d/'subset.cnf').write_bytes(target)
  (d/'conditioned-input-manifest.json').write_text(json.dumps({'group':g,'D':D,'archived_subset_cnf_sha256':sha(old),'old_roots':count,'added_units':units,'conditioned_cnf_sha256':sha(target),'unit_count':len(units)},indent=2)+'\n')
  print(d,sha(target),flush=True)
