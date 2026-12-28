from pathlib import Path
import json,hashlib,urllib.request,collections,sys
from splitA import decode,proof_hyps,restrict,reduction,child_source
P=json.load(open('activation-plan.json')); key='tripa_'+sys.argv[1]; c=P['cases'][key]; target=c['target'];sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
def fetch(pin):
 b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=90).read();assert hashlib.sha256(b).hexdigest()==pin['sha256'];return b.decode()
src=fetch(P['pins'][c['file']]);par=fetch(P['pins'][c['inputs'][-1]]);old={'steps':c['live_steps'],'ordered_lineage':[{'path':f,'sha256':P['pins'][f]['sha256']}for f in c['inputs']]}
audit={'original':key,'original_sha256':sha(src),'original_steps':old['steps'],'ordered_lineage':old['ordered_lineage'],'new_deterministic_refinements':[],'complete':False}
staged={};records=[];maxops=21813
def pass_one(s,pa,t,v,depth):
 d=decode(s);body,hs=proof_hyps(pa,t.rsplit('.H',1)[1])
 if d['steps']<=maxops and len(s.encode())<=524288:
  staged['proofs/'+t+'.lean']=s;records.append({'kind':'proof','target':t,'sha256':sha(s),'bytes':len(s.encode()),'steps':d['steps'],'max_slot':d['max_slot']});return True
 if depth>=4:return False
 if v is None:
  assigned={a for a,_ in hs};counts=collections.Counter(n['pivot']for j,n in enumerate(d['nodes'])if j in d['live']and n.get('pivot')is not None and 1<=n['pivot']<=128 and n['pivot']not in assigned)
  opts=[]
  for vv,_ in counts.most_common(6):
   a,b=restrict(d,vv,False),restrict(d,vv,True)
   if a is not None and b is not None:opts.append((max(a['steps'],b['steps']),vv,a,b))
  if not opts:return False
  opts.sort(key=lambda z:z[:2]);_,v,a,b=opts[0];audit['new_deterministic_refinements'].append({'target':t,'depth':depth,'before':d['steps'],'top6_projected_existing_DAG':[(vv,aa['steps'],bb['steps'])for _,vv,aa,bb in opts]})
 else:a,b=restrict(d,v,False),restrict(d,v,True);assert [a['steps'],b['steps']]==old['one_split_choices'][0]['steps']
 try:r,_=reduction(t,v,body,hs);ch=[child_source(s,d,z,t,v,val,body,hs)for z,val in [(a,False),(b,True)]]
 except AssertionError as e:
  print("EMISSION_BLOCK",t,repr(e),flush=True);return False
 if len(r.encode())>524288:return False
 if any(len(ss.encode())>524288 for _,ss,_ in ch):print("TRANSIENT_INTERMEDIATE_ONLY",t,[len(ss.encode())for _,ss,_ in ch],flush=True)
 staged['reductions/'+t+'.R1.lean']=r;records.append({'kind':'reduction','target':t,'sha256':sha(r),'bytes':len(r.encode()),'pivot':v,'children':[tt for tt,ss,ii in ch]})
 results=[pass_one(ss,r,tt,None,depth+1) for tt,ss,ii in ch];return all(results)
ok=pass_one(src,par,target,None,0);audit['complete']=ok
if ok:
 audit['nodes']=records;out=Path('sole'+sys.argv[1]+'-bounded');out.mkdir(exist_ok=True)
 for f,s in staged.items():
  q=out/f;q.parent.mkdir(exist_ok=True,parents=True);q.write_text(s)
Path('sole'+sys.argv[1]+'-bounded.json').write_text(json.dumps(audit,indent=2)+'\n');print('COMPLETE',ok,'nodes',len(records),'leaves',[(x['steps'],x['bytes'])for x in records if x['kind']=='proof'],flush=True)
