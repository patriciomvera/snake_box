from pathlib import Path
import json,hashlib,collections
from splitA import decode,proof_hyps,restrict,reduction,child_source
base=Path('next-major-candidates/tripa_0076');p=json.load(open(base/'manifest.json'));r=p['nodes'][0];x=p['nodes'][1];t=x['target'];parent=(base/('reductions/'+r['target']+'.R1.lean')).read_text();s=(base/('proofs/'+t+'.lean')).read_text();sha=lambda z:hashlib.sha256(z.encode()).hexdigest();assert sha(parent)==r['sha256'] and sha(s)==x['sha256'];old=json.load(open('next_0-final-receipts/next_0076_00.json'));assert old['sha256']==r['sha256'] and old['target']==r['target']
d=decode(s);assert d['steps']==29770
body,hs=proof_hyps(parent,t.rsplit('.H',1)[1]);assigned={v for v,_ in hs};cnt=collections.Counter(n['pivot']for j,n in enumerate(d['nodes'])if j in d['live']and n.get('pivot')is not None and 1<=n['pivot']<=128 and n['pivot']not in assigned);opts=[]
for v,_ in cnt.most_common(6):
 a,b=restrict(d,v,False),restrict(d,v,True)
 if a is not None and b is not None:opts.append((max(a['steps'],b['steps']),v,a,b))
opts.sort(key=lambda z:z[:2]);report={'original':'tripa_0076','accepted_root':r,'accepted_root_receipt':{'source_sha256':old['sha256'],'receipt_sha256':old['receipt_sha256'],'job':old['job']},'repaired_only_target':t,'old_source_sha256':x['sha256'],'old_steps':d['steps'],'options':[{'pivot':v,'steps':[a['steps'],b['steps']]}for _,v,a,b in opts],'status':'UNVERIFIED; no dispatch','complete':False};ok=False
if opts and opts[0][0]==23393 and opts[0][1]==64:
 _,v,a,b=opts[0]
 rr,_=reduction(t,v,body,hs)
 ch=[child_source(s,d,z,t,v,val,body,hs)for z,val in [(a,False),(b,True)]]
 if all(len(si.encode())<=524288 for _,si,_ in ch):
  out=Path('sole0076-bounded');out.mkdir(exist_ok=True);files={'reductions/'+t+'.R1.lean':rr};nodes=[{'kind':'reduction','target':t,'sha256':sha(rr),'bytes':len(rr.encode()),'children':[tt for tt,_,_ in ch]}]
  for tt,si,info in ch:
   if info['actual_steps']<=21813:
    files['proofs/'+tt+'.lean']=si;nodes.append({'kind':'proof','target':tt,'sha256':sha(si),'bytes':len(si.encode()),'steps':info['actual_steps']});continue
   assert info['actual_steps']==23393
   d2=decode(si);body2,hs2=proof_hyps(rr,tt.rsplit('.H',1)[1]);assigned2={v for v,_ in hs2};cnt2=collections.Counter(n['pivot']for j,n in enumerate(d2['nodes'])if j in d2['live']and n.get('pivot')is not None and 1<=n['pivot']<=128 and n['pivot']not in assigned2);opts2=[]
   for v2,_ in cnt2.most_common(6):
    a2,b2=restrict(d2,v2,False),restrict(d2,v2,True)
    if a2 is not None and b2 is not None:opts2.append((max(a2['steps'],b2['steps']),v2,a2,b2))
   opts2.sort(key=lambda z:z[:2]);report['only_residual_refinement']=[{'pivot':v2,'steps':[a2['steps'],b2['steps']]}for _,v2,a2,b2 in opts2]
   if not opts2 or opts2[0][0]>21813:
    Path('sole0076-bounded-repair.json').write_text(json.dumps(report,indent=2)+'\n');raise SystemExit('bounded residual unavailable')
   _,v2,a2,b2=opts2[0];rr2,_=reduction(tt,v2,body2,hs2);ch2=[child_source(si,d2,z,tt,v2,val,body2,hs2)for z,val in [(a2,False),(b2,True)]]
   if any(len(sf.encode())>524288 for _,sf,_ in ch2):
    Path('sole0076-bounded-repair.json').write_text(json.dumps(report,indent=2)+'\n');raise SystemExit('bounded residual exceeds source cap')
   files['reductions/'+tt+'.R1.lean']=rr2;nodes.append({'kind':'reduction','target':tt,'sha256':sha(rr2),'bytes':len(rr2.encode()),'children':[t2 for t2,_,_ in ch2]})
   for t2,sf,inf in ch2:
    files['proofs/'+t2+'.lean']=sf;nodes.append({'kind':'proof','target':t2,'sha256':sha(sf),'bytes':len(sf.encode()),'steps':inf['actual_steps']})
  for n in p['nodes'][2:]:
   f=('reductions/'+n['target']+'.R1.lean')if n['type']=='reduction' else 'proofs/'+n['target']+'.lean';si=(base/f).read_text();assert sha(si)==n['sha256'];files[f]=si;nodes.append({'kind':n['type'],**{k:v for k,v in n.items()if k!='type'}})
  for f,b in files.items():
   q=out/f;q.parent.mkdir(exist_ok=True,parents=True);q.write_text(b)
  report['complete']=True;report['nodes']=nodes;ok=True
Path('sole0076-bounded-repair.json').write_text(json.dumps(report,indent=2)+'\n');print('COMPLETE',ok,report['options'][:1],[(n['kind'],n.get('steps'))for n in report.get('nodes',[])],flush=True)
