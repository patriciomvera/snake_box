"""Recover precisely the archived used-root CNFs for P127/P1221/P1231.
No new model, geometric restriction, or path enumeration."""
import zipfile,io,hashlib,json,re
from pathlib import Path
import os
A=Path(os.environ.get('FIVE_CHECKED','../c5triangle/Five-checked.zip'))
assert hashlib.sha256(A.read_bytes()).hexdigest()=='56e6b53db72f325208daf41d4558248fa165a5f61e3d195b7d2c0f587d579256'
expected={'127':'01545aec938faceca3bf09b54d107304e92773368752a1556984b736105c9e0b','1221':'6651254f6fcd788402d208afb3fa18de46bb6a881ba48177633b02d2323c43d4','1231':'6a077b371ea83c030faf42fa6af3f42b2373ba0397fb7400f8330104b30acb40'}
def sha(b):return hashlib.sha256(b).hexdigest()
def mask(lits):return sum(1<<(2*abs(x)+(x<0)) for x in set(lits))
with zipfile.ZipFile(A) as z:
 for g,h in expected.items():
  group='P'+g;d=Path(group);d.mkdir(exist_ok=True)
  raw=z.read('Source-'+g+'.zip');assert sha(raw)==h
  with zipfile.ZipFile(io.BytesIO(raw)) as src:
   files={}
   for name in ['p.cnf','root_ids',group+'Link.lean',group+'Roots.lean',group+'Closed.lean',group+'Checker.lean']:
    b=src.read(group+'/'+name);(d/name).write_bytes(b);files[name]=sha(b)
   cnf=(d/'p.cnf').read_text().splitlines();p,k,n,m=cnf[0].split();n,m=int(n),int(m)
   assert (p,k)==('p','cnf') and len(cnf)==m+1
   rows=[tuple(map(int,l.split())) for l in (d/'root_ids').read_text().splitlines()]
   assert all(0<i<=m for i,_ in rows) and len({i for i,_ in rows})==len(rows)
   words=list(map(int,re.findall(r'Valid f (\d+)',(d/(group+'Roots.lean')).read_text())))
   assert words==[v for i,v in rows],(group,len(words),len(rows))
   res=[]
   for i,v in rows:
    ls=list(map(int,cnf[i].split()));assert ls[-1]==0 and mask(ls[:-1])==v,(group,i)
    res.append(cnf[i])
   out=('p cnf %d %d\n'%(n,len(res))+'\n'.join(res)+'\n').encode();(d/'subset.cnf').write_bytes(out)
   manifest={'group':group,'source_zip_sha256':h,'files_sha256':files,'original_root_count':m,'subset_root_count':len(rows),'variables':n,'subset_cnf_sha256':sha(out),'root_order_verified':True}
   (d/'subset-input-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
   print(json.dumps(manifest),flush=True)
