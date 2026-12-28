#!/usr/bin/env python3
"""Recreate exact seven unverified H4 candidate trees using only fixed recorded pivots.
No solver, no Lean/checker, no already accepted targets, no Juanito0258.
"""
import json,hashlib,urllib.request,sys
from pathlib import Path
from decodeA import decode
from splitA import proof_hyps,restrict,reduction,child_source
assert len(sys.argv)==4
plan=Path(sys.argv[1]);assert hashlib.sha256(plan.read_bytes()).hexdigest()=='fee9755d9ed4d78282f132718e241bf9b0d7383187aac42703cf2d7db6f4e857'
p=json.loads(plan.read_bytes());m=json.load(open(sys.argv[2]));out=Path(sys.argv[3]);out.mkdir(exist_ok=True)
allowed={'tripa_0233','tripa_0236','tripa_0238','tripa_0243','tripa_0250','tripa_0252','tripa_0255'}
assert {a['key']for a in m['candidates']}==allowed and len(m['candidates'])==len(allowed)
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
def fetch(pin):
 b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=90).read()
 assert hashlib.sha256(b).hexdigest()==pin['sha256'];return b.decode()
for a in m['candidates']:
 k=a['key'];c=p['cases'][k];assert c['target']==a['target'] and c['sha256']==a['original_sha256'] and c['live_steps']==a['original_steps']
 assert a['original_ordered_lineage']==[{'path':f,'sha256':p['pins'][f]['sha256']}for f in c['inputs']]
 specs={x['target']:x for x in a['nodes']};done=set()
 def rec(src,parent,target,depth):
  x=specs[target];assert target not in done and x['depth']==depth;done.add(target);d=decode(src)
  if x['type']=='proof':
   assert sha(src)==x['sha256'] and len(src.encode())==x['bytes']<=524288 and d['steps']==x['steps']<=30000 and d['max_slot']==x['maxslot']
   path=out/k/'proofs'/(target+'.lean');path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(src.encode());return
  assert x['type']=='reduction' and sha(src)==x['source_sha256'] and d['steps']==x['source_steps']
  body,hs=proof_hyps(parent,target.rsplit('.H',1)[1]);v=x['pivot'];assert v not in {a for a,_ in hs}
  r,_=reduction(target,v,body,hs);assert sha(r)==x['sha256'] and len(r.encode())==x['bytes']
  path=out/k/'reductions'/(target+'.R1.lean');path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(r.encode())
  for q,val,t in zip([restrict(d,v,False),restrict(d,v,True)],[False,True],x['children']):
   assert q is not None;tt,s,_=child_source(src,d,q,target,v,val,body,hs);assert tt==t;rec(s,r,t,depth+1)
 rec(fetch(p['pins'][c['file']]),fetch(p['pins'][c['inputs'][-1]]),c['target'],0)
 assert done==set(specs)
 print(k,'all exact source bytes, genuine tree and 30k envelope reconstructed',len(done))
