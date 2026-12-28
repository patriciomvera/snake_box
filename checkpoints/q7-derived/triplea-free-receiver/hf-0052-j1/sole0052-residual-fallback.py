from pathlib import Path
import json,hashlib,urllib.request,collections
from splitA import decode,proof_hyps,restrict,reduction,child_source
P=json.load(open('activation-plan.json'));key='tripa_0052';c=P['cases'][key];target=c['target'];src=Path('0052-exact-source.lean').read_text();sha=lambda s:hashlib.sha256(s.encode()).hexdigest();assert sha(src)==c['sha256']
pin=P['pins'][c['inputs'][-1]];par=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=60).read().decode();assert sha(par)==pin['sha256']
d=decode(src)
def opts(d,hs):
 assigned={v for v,_ in hs};counts=collections.Counter(n['pivot']for j,n in enumerate(d['nodes'])if j in d['live']and n.get('pivot')is not None and 1<=n['pivot']<=128 and n['pivot']not in assigned);out=[]
 for v,_ in counts.most_common(6):
  a,b=restrict(d,v,False),restrict(d,v,True)
  if a is not None and b is not None:out.append((max(a['steps'],b['steps']),v,a,b))
 return sorted(out,key=lambda z:z[:2])
body,hs=proof_hyps(par,target.rsplit('.H',1)[1]);first=opts(d,hs);assert first
_,v,a,b=first[0];audit={'scope':'same fixed 4-way route plus exactly one deterministic refinement on sole 27,757-step residual; no SAT, no alternative route search','key':key,'source_sha256':c['sha256'],'steps':d['steps'],'first_pivot':v,'first_steps':[a['steps'],b['steps']],'second':[]};r,_=reduction(target,v,body,hs);ch=[child_source(src,d,z,target,v,val,body,hs)for z,val in [(a,False),(b,True)]]
staged={'reductions/'+target+'.R1.lean':r};records=[{'kind':'reduction','target':target,'pivot':v,'sha256':sha(r),'bytes':len(r.encode()),'children':[t for t,s,i in ch]}]
for t,s,info in ch:
 d2=decode(s);body,hs=proof_hyps(r,t.rsplit('.H',1)[1]);ss=opts(d2,hs);audit['second'].append({'target':t,'steps':d2['steps'],'choices':[{'pivot':v2,'steps':[aa['steps'],bb['steps']]}for _,v2,aa,bb in ss]})
 if not ss:continue
 _,v2,aa,bb=ss[0]
 try:
  rr,_=reduction(t,v2,body,hs);ch2=[child_source(s,d2,z,t,v2,val,body,hs)for z,val in [(aa,False),(bb,True)]]
 except AssertionError:continue
 if any(len(si.encode())>524288 for _,si,_ in ch2):continue
 staged['reductions/'+t+'.R1.lean']=rr;records.append({'kind':'reduction','target':t,'pivot':v2,'sha256':sha(rr),'bytes':len(rr.encode()),'children':[tt for tt,_,_ in ch2]})
 for tt,si,ii in ch2:
  if ii['actual_steps']<=20000:
   staged['proofs/'+tt+'.lean']=si;records.append({'kind':'proof','target':tt,'sha256':sha(si),'bytes':len(si.encode()),'steps':ii['actual_steps'],'max_slot':ii['max_live_slots']});continue
  assert ii['actual_steps']==27757
  d3=decode(si);b3,h3=proof_hyps(rr,tt.rsplit('.H',1)[1]);ss3=opts(d3,h3);audit['only_residual_third']=[{'pivot':v3,'steps':[a3['steps'],b3x['steps']]}for _,v3,a3,b3x in ss3]
  if not ss3 or ss3[0][0]>20000:continue
  _,v3,a3,b3x=ss3[0]
  try:
   rr3,_=reduction(tt,v3,b3,h3);ch3=[child_source(si,d3,z,tt,v3,val,b3,h3)for z,val in [(a3,False),(b3x,True)]]
  except AssertionError:continue
  if any(len(s3.encode())>524288 for _,s3,_ in ch3):continue
  staged['reductions/'+tt+'.R1.lean']=rr3;records.append({'kind':'reduction','target':tt,'pivot':v3,'sha256':sha(rr3),'bytes':len(rr3.encode()),'children':[t3 for t3,_,_ in ch3]})
  for t3,s3,i3 in ch3:
   staged['proofs/'+t3+'.lean']=s3;records.append({'kind':'proof','target':t3,'sha256':sha(s3),'bytes':len(s3.encode()),'steps':i3['actual_steps'],'max_slot':i3['max_live_slots']})
ok=len(records)==9;audit['complete_safe_scope']=ok
if ok:
 audit['nodes']=records;audit['ordered_lineage']=[{'path':f,'sha256':P['pins'][f]['sha256']}for f in c['inputs']];out=Path('sole0052-residual-fallback');out.mkdir(exist_ok=True)
 for f,s in staged.items():
  p=out/f;p.parent.mkdir(exist_ok=True,parents=True);p.write_text(s)
Path('sole0052-residual-fallback.json').write_text(json.dumps(audit,indent=2)+'\n')
print('first',audit['first_pivot'],audit['first_steps'],'second',[(x['steps'],x['choices'][:1])for x in audit['second']],'safe',ok,flush=True)
