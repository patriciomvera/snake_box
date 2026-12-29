"""Verify the published conditional donor map, without fetching a single proof."""
from pathlib import Path
import hashlib,json
d=Path(__file__).resolve().parent
get=lambda p:json.loads((d/p).read_bytes())
sha=lambda x:hashlib.sha256(x).hexdigest()
assert __debug__
a=get('donor.json')
m={}
for p in sorted(d.glob('graph.*.json')):
 rows=get(p)
 assert not set(rows)&set(m)
 m.update(rows)
e=get('../route.json')
raw={}
for k in a['sealedRoots']:
 seal=get('../../'+e['recursive_seals'][k])
 assert seal['complete'] and not seal['remaining']
 raw.update(seal['receipts'])
vis=set()
def visit(k,chain):
 assert k not in vis
 vis.add(k)
 kind,h,ch,children=m[k]
 assert sha(bytes.fromhex(chain+h))==ch
 assert children==[k+str(i+1)for i in range(len(children))]
 if kind=='sealed':
  assert raw[k]['source']==h and raw[k]['chain']==ch
 else:assert k not in raw
 for j in children:visit(j,ch)
chain=a['outer'][0]
for h in a['outer'][1:]:chain=sha(bytes.fromhex(chain+h))
visit(a['root'],chain)
assert vis==set(m) and set(raw)<=vis and set(a['replacedDescendants']).isdisjoint(vis)
actual=set()
for key,p in [('batch012347','kit'),('bank3','../bank3/kit'),('fusion','../direct14424/kit')]:
 for k,v in get(p+'/scope.json')['rows'].items():
  assert m[k]==[key,v['source'],v['ordered_chain'],[]]
  assert k not in actual
  actual.add(k)
assert actual==set(a['conditionalOverrides'])
print('Graph verified. Conditional open positions',len(m)-len(raw),'sealed positions',len(raw))
