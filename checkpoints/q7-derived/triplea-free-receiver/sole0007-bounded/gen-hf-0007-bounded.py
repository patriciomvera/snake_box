import json,hashlib,pathlib,urllib.request,re
from pathlib import Path
base=Path('.'); parent=json.load(open('activation-plan.json'));a=json.load(open('sole0007-bounded.json')); c0=parent['cases'][a['original']];assert a['complete'] and len(a['nodes'])==7
ref='797d88b57f04a495ecf16553a2391545fbf085e8';source_prefix='checkpoints/q7-derived/triplea-free-receiver/sole0007-bounded/sole0007-bounded/';claimsref='721f79885462a39a587a0645b20e15f852018ccb';claimspath='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/LOCAL_CLAIMS.json'
raw=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+claimsref+'/'+claimspath,timeout=90).read();cl=json.loads(raw);reserved=[x['target']if isinstance(x,dict)else x for x in cl['local_active_or_reserved']];assert c0['target'] not in set(cl['accepted'])|set(reserved)
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
p={k:parent[k] for k in ['checker','fc','lean','root']};p.update(schema='q7-triplea-sole0007-bounded-hf2-v1',source_ref=ref,manifest_ref=ref,claims_ref=claimsref,claims_path=claimspath,claims_sha256=sha(raw),excluded_accepted=cl['accepted'],excluded_reserved=reserved,dependency_policy='Cross-shard ancestor source kernel compiled by unchanged checker; no reduction or whole-parent credit until exact separate receipts for all nodes.',thread_transport_policy=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy'])
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'];pins={f:parent['pins'][f]for f in tools+c0['inputs']};cases={};keylist=[]
for i,x in enumerate(a['nodes']):
 t=x['target'];g='repair_0007_%02d_00'%i;keylist.append(g);isred=x['kind']=='reduction';f=('reductions/'+t+'.R1.lean') if isred else 'proofs/'+t+'.lean';b=(base/'sole0007-bounded'/f).read_bytes();assert sha(b)==x['sha256']
 inputs=list(c0['inputs']);other=t
 extra=[]
 while other!=c0['target']:
  other=other.rsplit('.R1.H',1)[0];extra.append('reductions/'+other+'.R1.lean')
 inputs+=list(reversed(extra));assert all(f0 in pins for f0 in inputs)
 pins[f]={'ref':ref,'path':source_prefix+f,'sha256':sha(b),'bytes':len(b),'git_blob':blob(b)}
 cases[g]={'target':t,'file':f,'sha256':sha(b),'subgoals':2 if isred else 0,'inputs':inputs,'live_steps':x.get('steps',0),'group':a['original']}
p.update(cases=cases,pins=pins,shards={'shard_left':keylist[:4],'shard_right':keylist[4:]},original_groups={a['original']:keylist})
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-0007-bounded-plan.json').write_bytes(b);ph=sha(b)
s=Path('run-triplea-hf0052-fallback3.sh').read_text()
s=s.replace('cb2a25ca0a85b0351e22f70135e70842442f52daef7a80e4e9cc73f5a87aa7e2',ph).replace('q7-triplea-sole0052-fallback-hf3-v1',p['schema']).replace('b7647198562d2c69da86f6383e89ee4c753b25bf',ref)
orig=json.load(open('hf-0052-fallback3-plan.json'));s=s.replace(repr(orig['shards']),repr(p['shards'])).replace('len(C)==9','len(C)==7').replace("==4 and sum(c['subgoals']==0 for c in C.values())==5","==3 and sum(c['subgoals']==0 for c in C.values())==4").replace("len({c['target']for c in C.values()})==9","len({c['target']for c in C.values()})==7").replace('tripa_0052','tripa_0007').replace('repair_0052_00_00','repair_0007_00_00').replace('sole0052-fallback/sole0052-ready-fallback/', 'sole0007-bounded/sole0007-bounded/')
s=s.replace("and all(len(v)==3 for v in G.values())","and sorted(map(len,G.values()))==[3,4]").replace("assert 'tripa_0007' in claims['excluded_kai_hf_priority8']['keys']\n","")
Path('run-triplea-hf0007-bounded.sh').write_text(s);print(ph,sha(s.encode()),p['shards'])
