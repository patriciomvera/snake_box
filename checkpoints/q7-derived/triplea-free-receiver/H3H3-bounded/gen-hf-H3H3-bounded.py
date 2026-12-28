import json,hashlib,pathlib,urllib.request,re
from pathlib import Path
parent=json.load(open('activation-plan.json'));ref='7107976527bd1df8aac3127b5a83c1bed4ccdf03';prefix='checkpoints/q7-derived/triplea-free-receiver/H3H3-bounded/';claimsref='8c8687d999d7278ec5f9e00e8b85c38b6d5460e7';claimspath='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/LOCAL_CLAIMS.json'
raw=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+claimsref+'/'+claimspath,timeout=90).read();cl=json.loads(raw);reserved=[x['target']if isinstance(x,dict)else x for x in cl['local_active_or_reserved']]
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
p={k:parent[k]for k in ['checker','fc','lean','root']};p.update(schema='q7-triplea-H3H3-bounded-hf15-v1',source_ref=ref,manifest_ref=ref,claims_ref=claimsref,claims_path=claimspath,claims_sha256=sha(raw),excluded_accepted=cl['accepted'],excluded_reserved=reserved,dependency_policy='Cross-shard ancestor source kernel compiled by unchanged checker; all exact separate receipts required for whole parent.',thread_transport_policy=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy'])
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'];pins={f:parent['pins'][f]for f in tools};cases={};shards={};groups={}
for k,cuts in [('0175',[4,4,3]),('0176',[4,3,3,3]),('0184',[3,3,3]),('0185',[3,3,3]),('0197',[4,3])]:
 a=json.load(open('sole'+k+'-bounded.json'));g='tripa_'+k; c0=parent['cases'][g];assert a['complete'] and c0['target'] not in set(cl['accepted'])|set(reserved);pins.update({f:parent['pins'][f]for f in c0['inputs']});keys=[]
 for i,x in enumerate(a['nodes']):
  t=x['target'];key='repair_%s_%02d_00'%(k,i);keys.append(key);isred=x['kind']=='reduction';f='reductions/'+t+'.R1.lean' if isred else 'proofs/'+t+'.lean';b=(Path('sole'+k+'-bounded')/f).read_bytes();assert sha(b)==x['sha256']
  inputs=list(c0['inputs']);other=t;extra=[]
  while other!=c0['target']:
   other=other.rsplit('.R1.H',1)[0];extra.append('reductions/'+other+'.R1.lean')
  inputs+=list(reversed(extra));assert all(f0 in pins for f0 in inputs)
  pins[f]={'ref':ref,'path':prefix+'sole'+k+'-bounded/'+f,'sha256':sha(b),'bytes':len(b),'git_blob':blob(b)}
  cases[key]={'target':t,'file':f,'sha256':sha(b),'subgoals':2 if isred else 0,'inputs':inputs,'live_steps':x.get('steps',0),'group':g}
 off=0;groups[g]=keys
 for i,n in enumerate(cuts):
  shards[k+'_'+str(i)]=keys[off:off+n];off+=n
 assert off==len(keys)
p.update(cases=cases,pins=pins,shards=shards,original_groups=groups,proposed_exclusive_not_dispatched=['tripa_0175','tripa_0176','tripa_0184','tripa_0185','tripa_0197'],hard_job_seconds=3600)
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-H3H3-plan.json').write_bytes(b);ph=sha(b)
s=Path('run-triplea-hf0007-bounded.sh').read_text();old=json.load(open('hf-0007-bounded-plan.json'));s=s.replace('9f2cd239c33252e9596c60b6d512383d6b656270c94a33078226731511258347',ph).replace('q7-triplea-sole0007-bounded-hf2-v1',p['schema']).replace('797d88b57f04a495ecf16553a2391545fbf085e8',ref).replace(repr(old['shards']),repr(p['shards'])).replace('len(C)==7','len(C)==49').replace("=={'tripa_0007'}","=={'tripa_0175','tripa_0176','tripa_0184','tripa_0185','tripa_0197'}").replace("==3 and sum(c['subgoals']==0 for c in C.values())==4","==22 and sum(c['subgoals']==0 for c in C.values())==27").replace("len({c['target']for c in C.values()})==7","len({c['target']for c in C.values()})==49")
s=s.replace("P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/sole0007-bounded/sole0007-bounded/'+f","P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/H3H3-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f").replace('<=21813','<=21813')
s=s.replace("t.startswith(p['root']+'.R1.H1')","t.startswith(p['root']+'.R1.H3.R1.H3')")
s=s.replace("assert set(ks)==set(flat) and sorted(map(len,G.values()))==[3,4]","assert set(ks)=={k for k in flat if C[k]['group']==g}\nassert sorted(map(len,G.values()))==[3]*11+[4]*4")
s=s.replace("{p['cases']['repair_0007_00_00']['target']}","{p['cases'][p['original_groups'][g][0]]['target'] for g in p['original_groups']}")
Path('run-triplea-hf-H3H3.sh').write_text(s);print(ph,sha(s.encode()),p['shards'])
