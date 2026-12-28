#!/usr/bin/env python3
"""Recreate exactly the four already-statically-audited OOM-only candidates.
Uses only immutable already-published proof source and original parent, no search.
"""
import pathlib,json,urllib.request,hashlib,sys
from decodeA import decode
from splitA import proof_hyps,restrict,reduction,child_source
from pathlib import Path
p=json.load(open(sys.argv[1]));m=json.load(open(sys.argv[2]));out=Path(sys.argv[3]);out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(Path(sys.argv[1]).read_bytes())=='fee9755d9ed4d78282f132718e241bf9b0d7383187aac42703cf2d7db6f4e857'
for a in m['candidates']:
 k=a['key'];c=p['cases'][k];pin=p['pins'][c['inputs'][-1]]
 def fetch(x):
  u='https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path'];b=urllib.request.urlopen(u,timeout=90).read();assert sha(b)==x['sha256'];return b.decode()
 src=fetch(p['pins'][c['file']]);par=fetch(pin)
 assert c['sha256']==a['original_sha256'] and pin['sha256']==a['parent_sha256'] and c['target']==a['target']
 d=decode(src);key=c['target'];body,hs=proof_hyps(par,key.rsplit('.H',1)[1]);v=a['pivot']; assert v not in {x for x,_ in hs}
 r,_=reduction(key,v,body,hs);assert sha(r.encode())==a['reduction_sha256']
 dest=out/k;dest.mkdir(exist_ok=True);(dest/'reduction.lean').write_bytes(r.encode())
 for i,(j,val) in enumerate([(restrict(d,v,False),False),(restrict(d,v,True),True)]):
  assert j is not None
  t,s,info=child_source(src,d,j,key,v,val,body,hs)
  assert info|{'target':t}==a['children'][i]
  (dest/f'child{i+1}.lean').write_bytes(s.encode())
 print(k,'exact two-child source readback')
