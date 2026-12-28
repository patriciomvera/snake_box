from pathlib import Path
import json,hashlib,collections
from splitA import decode,proof_hyps,restrict,reduction,child_source
P=json.load(open('activation-plan.json'));key='tripa_0189';c=P['cases'][key];target=c['target']
base=Path('oom-split-candidates')/key;m=json.load(open(base/'manifest.json'))
sha=lambda b:hashlib.sha256(b.encode()).hexdigest()
src=Path('oom-originals/tripa_0189.lean').read_text();assert sha(src)==c['sha256']==m['original_sha256']
r=(base/'reduction.lean').read_text();assert sha(r)==m['reduction_sha256']
staged={'reductions/'+target+'.R1.lean':r};records=[{'kind':'reduction','target':target,'pivot':m['pivot'],'sha256':sha(r),'bytes':len(r.encode()),'children':[x['target']for x in m['children']]}];audit=[]
for i,x in enumerate(m['children'],1):
 s=(base/f'child{i}.lean').read_text();assert sha(s)==x['sha256'];d=decode(s);t=x['target'];assert d['steps']==x['actual_steps']
 body,hs=proof_hyps(r,t.rsplit('.H',1)[1]);assigned={v for v,_ in hs}
 counts=collections.Counter(n['pivot']for j,n in enumerate(d['nodes'])if j in d['live'] and n.get('pivot')is not None and 1<=n['pivot']<=128 and n['pivot'] not in assigned)
 options=[]
 for v,_ in counts.most_common(6):
  a,b=restrict(d,v,False),restrict(d,v,True)
  if a is not None and b is not None:options.append((max(a['steps'],b['steps']),v,a,b))
 options.sort(key=lambda z:z[:2]);audit.append({'child':t,'steps':d['steps'],'options':[{'pivot':v,'steps':[a['steps'],b['steps']]}for _,v,a,b in options]})
 if not options or options[0][0]>20000:continue
 _,v,a,b=options[0]
 try:
  rr,_=reduction(t,v,body,hs);ch=[child_source(s,d,z,t,v,val,body,hs)for z,val in [(a,False),(b,True)]]
 except AssertionError:continue
 if any(len(si.encode())>524288 for _,si,_ in ch):continue
 staged['reductions/'+t+'.R1.lean']=rr;records.append({'kind':'reduction','target':t,'pivot':v,'sha256':sha(rr),'bytes':len(rr.encode()),'children':[tt for tt,_,_ in ch]})
 for tt,ss,info in ch:
  staged['proofs/'+tt+'.lean']=ss;records.append({'kind':'proof','target':tt,'sha256':sha(ss),'bytes':len(ss.encode()),'steps':info['actual_steps'],'max_slot':info['max_live_slots']})
ok=len(records)==7
report={'key':key,'target':target,'original_sha256':c['sha256'],'original_steps':c['live_steps'],'ordered_lineage':[{'path':f,'sha256':P['pins'][f]['sha256']}for f in c['inputs']],'one_pass_child_refinement':audit,'complete_safe_scope':ok}
if ok:
 report['nodes']=records;out=Path('sole0189-candidates');out.mkdir(exist_ok=True)
 for f,s in staged.items():
  p=out/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
Path('sole0189-bounded.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'ok':ok,'first_choices':[a['options'][:1]for a in audit],'terminal_steps':[m['steps']for m in records if m['kind']=='proof']},indent=2))
