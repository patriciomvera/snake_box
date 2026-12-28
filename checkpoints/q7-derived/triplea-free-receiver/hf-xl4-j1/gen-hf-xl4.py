import json,hashlib,urllib.request,re
from pathlib import Path
A=json.load(open('hf-priority8-fixed-plan.json'));p=json.load(open('hf-0164-xl-j1-plan.json'));keys=['tripa_0059','tripa_0121','tripa_0125','tripa_0127'];ref='73de6cabbb267f81a740c6e446e00caa5dab69ac'
b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+A['prefix']+'LOCAL_CLAIMS.json',timeout=60).read();j=json.loads(b);res=[x['target']if isinstance(x,dict)else x for x in j['local_active_or_reserved']];assert set(keys)<=set(j['excluded_kai_hf_priority8']['keys']);assert not set(A['cases'][k]['target']for k in keys)&(set(j['accepted'])|set(res))
p.update(schema='q7-triplea-xl4-j1-v1',claims_ref=ref,claims_sha256=hashlib.sha256(b).hexdigest(),excluded_accepted=j['accepted'],excluded_reserved=res,cases={k:A['cases'][k]for k in keys},corrections={k:A['corrections'][k]for k in keys},shards={k:[k]for k in keys},balanced_steps={k:A['cases'][k]['live_steps']for k in keys},whole_parent_candidates={k:A['whole_parent_candidates'][k]for k in keys},failure_class={k:'prior_native32_26GiB_aggregate_guard_exit137'for k in keys})
p['pins']={f:v for f,v in A['pins'].items()if '/'not in f or any(f in [p['cases'][k]['file'],*p['cases'][k]['inputs']]for k in keys)}
p['thread_transport_policy'].pop('source_identical_previous_corrected_sha256',None)
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-xl4-j1-plan.json').write_bytes(b);sha=hashlib.sha256(b).hexdigest()
s=Path('run-triplea-hf0164-xl-j1.sh').read_text().replace('c3408a722c131bac3167bc48f1a265dc96ac50a000592414df472e9c41888770',sha).replace('q7-triplea-hf0164-xl-thread1-v1','q7-triplea-xl4-j1-v1').replace("and len(targets)==1","and len(targets)==4")
s=re.sub(r'^assert G==.*? and set\(C\)==.*$',"assert G=="+repr(p['shards'])+" and set(C)=="+repr(set(keys)),s,count=1,flags=re.M)
s=s.replace("assert 'tripa_0164' in claims['excluded_kai_hf_priority8']['keys']","assert set(G)<=set(claims['excluded_kai_hf_priority8']['keys'])")
Path('run-triplea-hf-xl4-j1.sh').write_text(s);print(sha,hashlib.sha256(s.encode()).hexdigest())
