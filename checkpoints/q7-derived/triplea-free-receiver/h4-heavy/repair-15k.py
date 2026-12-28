#!/usr/bin/env python3
"""Prepare only exact settled heavy H4 source candidates from already archived Store4 program.
Split genuine unresolved target by actual occupancy, contract existing proof DAG deterministically.
Use <30k terminal replay envelope and 512KiB, no solver/Lean/dispatch.
"""
from pathlib import Path
import json,hashlib,urllib.request,collections,sys
from splitA import decode,proof_hyps,restrict,reduction,child_source
P=json.load(open('h4-activation-plan.json'));assert hashlib.sha256(Path('h4-activation-plan.json').read_bytes()).hexdigest()=='432cd21cbe9eec54116e16f32018641fde83401f0ebe1be738959e4438ae2624'
keys=['h4_0233_04','h4_0236_01']
assert set(sys.argv[1:])<=set(keys) and sys.argv[1:]
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
def fetch(pin):
 u='https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path']
 b=urllib.request.urlopen(u,timeout=90).read();assert hashlib.sha256(b).hexdigest()==pin['sha256'];return b.decode()
def go(src,par,target,depth,manifest,staged):
 dec=decode(src);size=len(src.encode())
 if dec['steps']<=15000 and size<=524288:
  staged['proofs/'+target+'.lean']=src
  manifest.append({'type':'proof','target':target,'sha256':sha(src),'bytes':size,'steps':dec['steps'],'maxslot':dec['max_slot'],'depth':depth});return
 assert depth<2,('envelope after 2 actual occupancy splits',target,dec['steps'],size)
 body,hs=proof_hyps(par,target.rsplit('.H',1)[1]);assigned={v for v,_ in hs}
 counts=collections.Counter(x['pivot']for i,x in enumerate(dec['nodes'])if i in dec['live'] and x.get('pivot')is not None and 1<=x['pivot']<=128 and x['pivot']not in assigned)
 choices=[]
 for v,_ in counts.most_common(12):
  a,b=restrict(dec,v,False),restrict(dec,v,True)
  if a is None or b is None or max(a['steps'],b['steps'])>=dec['steps']:continue
  try:r,_=reduction(target,v,body,hs);cc=[child_source(src,dec,d,target,v,val,body,hs)for d,val in [(a,False),(b,True)]]
  except AssertionError:continue
  # Prefer both final children safe, then minimum number of further genuine splits, then longest actual replay.
  score=(sum(x[2]['actual_steps']>15000 or x[2]['bytes']>524288 for x in cc), max(x[2]['actual_steps']for x in cc),sum(x[2]['actual_steps']for x in cc))
  choices.append((score,v,r,cc))
 assert choices,('no valid exact physical pivot',target)
 for score,v,r,cc in sorted(choices,key=lambda x:x[0])[:4]:
  tmp=[];files={}
  try:
   for t,s,_ in cc:go(s,r,t,depth+1,tmp,files)
  except AssertionError:continue
  staged['reductions/'+target+'.R1.lean']=r
  manifest.append({'type':'reduction','target':target,'sha256':sha(r),'bytes':len(r.encode()),'pivot':v,'source_steps':dec['steps'],'source_sha256':sha(src),'depth':depth,'children':[t for t,s,info in cc]})
  manifest.extend(tmp);staged.update(files);return
 raise AssertionError(('no legal envelope path',target,dec['steps'],size))
out=Path('h4-repair-candidates');out.mkdir(exist_ok=True)
for k in sys.argv[1:]:
 c=P['cases'][k];target=c['target'];assert target.startswith(P['root']+'.R1.H4')
 src=fetch(P['pins'][c['file']]);par=fetch(P['pins'][c['inputs'][-1]])
 manifest=[];staged={}
 try:go(src,par,target,0,manifest,staged)
 except AssertionError as e:print(k,'NO LEGAL CANDIDATE',repr(e),flush=True);continue
 root=out/k;root.mkdir(exist_ok=True)
 for f,s in staged.items():
  d=root/f;d.parent.mkdir(exist_ok=True);d.write_text(s)
 record={'key':k,'target':target,'original_sha256':c['sha256'],'original_steps':c['live_steps'],'original_ordered_lineage':[{'path':f,'sha256':P['pins'][f]['sha256']}for f in c['inputs']],'nodes':manifest,'status':'UNVERIFIED; no dispatch'}
 (root/'manifest.json').write_text(json.dumps(record,indent=2)+'\n')
 print(k,[(a['type'],a.get('steps',a.get('pivot')),a['bytes'])for a in manifest],flush=True)

