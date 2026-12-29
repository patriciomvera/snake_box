"""Convert downloaded public Actions job logs to auditable raw receipt records."""
import json,re,sys
from pathlib import Path
for arg in sys.argv[1:]:
 path=Path(arg)
 assert path.stem.isdecimal()
 rows={}
 for line in path.read_text(encoding="utf-8-sig").splitlines():
  line=re.sub('^[0-9:T.Z-]+ ','',line)
  if not re.match(r'^Q7_(LINEAGE|HF_(HASH|RECEIPT|ACCEPTED|UNVERIFIED)) even4_delivery4242244233',line):continue
  tag,key,*args=line.split()
  if tag=='Q7_LINEAGE':
   assert key not in rows
   rows[key]=dict(lineage=args,f={})
  d=rows[key]
  if tag=='Q7_HF_HASH':
   name,size,h=args;assert name not in d['f'];d['f'][name]=[int(size),h,[],None]
  if tag=='Q7_HF_RECEIPT':
   name,i,count,x=args;p=d['f'][name];assert int(i)==len(p[2])+1 and p[3] in (None,int(count))
   p[2].append(x);p[3]=int(count)
  if tag in ('Q7_HF_ACCEPTED','Q7_HF_UNVERIFIED'):
   assert 'status' not in d
   d['status']=tag[6:]
 with path.with_suffix('.json').open("x") as fp:json.dump(rows,fp,separators=(',',':'))
