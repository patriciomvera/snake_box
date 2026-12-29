"""Read-only C4.H2.H1 closure overlay. Run from this directory in the pinned source branch."""
from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent
d=root.parent
g=json.loads((root/'route.json').read_bytes())
def read(name):return json.loads((d/name).read_bytes())
def sha(v):return hashlib.sha256(v).hexdigest()
assert sha((d/'index.json').read_bytes())==g['index_sha256']
a=read('index.json');r=a['nodes'];s=read(g['baseline_overlay'])
assert s['graph_sha256']==g['index_sha256'] and s['checker']==a['oma']
assert all(k.startswith(('424222','424223','4242244')) for k in s['unresolved_frontier'])
def branch(k):return {i for i in r if i.startswith(k)}
def kids(k):return [('' if k=='0' else k)+str(i+1)for i in range(r[k][3])]
assert sorted(c for k in r for c in kids(k))==sorted(set(r)-{'0'})
par=sha(b''.join(bytes.fromhex(h) for p,h in sorted(a['parents'].items(),key=lambda a:len(a[0]))))
for k,(_,h,ch,_) in r.items():
 prev=par if k=='0' else r[k[:-1] or '0'][2]
 assert sha(bytes.fromhex(prev+h))==ch
known=set(s['evidence'])
for k,path in g['recursive_seals'].items():
 v=read(path)
 assert v['checker']==a['oma']
 if k=='424222':
  assert v['root']==k and v['registered']+v['recovered']==v['total']==len(branch(k))==246
  assert len(known&branch(k))==v['registered']
 elif k=='424223':
  assert not v['open_keys'] and set(v['rows'])==branch(k) and all(z['closed'] and z['accepted'] for z in v['rows'].values())
 else:
  assert v['roots']==[k] and v['complete'] and not v['remaining'] and set(v['receipts'])==branch(k)
 known.update(branch(k))
remaining=set(r)-known
assert remaining==set(g['openJoins']).union(*(branch(k) for k in g['openSubtrees']))
assert len(remaining)==g['remaining'] and len(known)==g['known']
closed=set()
for k in sorted(known-{'0'},key=len,reverse=True)+['0']:
 if k in known and set(kids(k))<=closed:closed.add(k)
assert '0' not in closed
for k,v in g['route'].items():
 assert v['children']==kids(k) and (k in closed)==(v['state'] in ('closed per overlay','sealed')),k
print(a['original'],len(r),len(known),len(remaining),'root closed:', '0' in closed)
