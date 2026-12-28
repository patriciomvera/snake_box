"""Summarize current C4 failures only after results.py has verified the raw hashes."""
from pathlib import Path
import json,base64,gzip,hashlib
d=Path(__file__).resolve().parent
load=lambda f:json.loads((d/f).read_bytes())
a=load('checked.json')['rows'];p=load('plan.json');alias=load('alias.json')
groups={};failures={};blocked=[];ready=[];pending=[]
for g,keys in p['groups'].items():
 groups[g]={'size':len(keys),'accepted':sum(a[k]['accepted'] for k in keys)}
 for k in keys:
  v=a[k]
  if v['accepted']:continue
  if 'job' not in v:pending.append(k);continue
  raw=load(str(v['job'])+'.json')['even4_delivery'+k]
  if 'status' not in raw:
   assert v['children']
   if all(a[c]['closed'] for c in v['children']):ready.append(k);continue
   blocked.append(k);continue
  assert raw['status']=='UNVERIFIED'
  size,h,chunks,n=raw['f']['verdict.json']
  b=gzip.decompress(base64.b64decode(''.join(chunks),validate=True));assert hashlib.sha256(b).hexdigest()==h
  verdict=json.loads(b);reason=verdict['reason']
  o=dict(job=v['job'],source=v['source'],ordered_chain=v['ordered_chain'],verdict=h,reason=reason)
  if 'Invalid field `poolC`' in verdict['log']:
   assert alias[k]['original_source']==v['source'];o.update(reason='unused poolC',candidate=alias[k])
  failures[k]=o
assert sum(g['accepted']for g in groups.values())+len(pending)+len(ready)+len(blocked)+len(failures)==218
print(json.dumps(dict(accepted=sum(v['accepted']for v in a.values()),groups=groups,failures=failures,ready=ready,blocked=blocked,pending=pending),sort_keys=True,separators=(',',':')))
