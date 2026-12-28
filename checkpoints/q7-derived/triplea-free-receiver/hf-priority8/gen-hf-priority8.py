import json,hashlib,urllib.request
from pathlib import Path
A=json.load(open('activation-plan.json'));f=json.load(open('triplea-major-frontier-v3.json'))
P=json.load(open('245-native-plan.json'))
keys=['tripa_'+k for k in ['0052','0164','0063','0101','0059','0121','0125','0127']]
assert len(keys)==8 and 'tripa_0245' not in keys
claimsref='428dcfbc55f2830067f7c1f86613b0881ba0f2ff';prefix=A['prefix']
b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+claimsref+'/'+prefix+'LOCAL_CLAIMS.json',timeout=60).read()
j=json.loads(b);targets=[A['cases'][k]['target'] for k in keys];accepted=j['accepted'];reserved=[x['target'] if isinstance(x,dict) else x for x in j['local_active_or_reserved']];assert not (set(targets)&(set(accepted)|set(reserved)))
P.update(schema='q7-triplea-hf-priority8-source-only-v1',claims_ref=claimsref,claims_sha256=hashlib.sha256(b).hexdigest(),excluded_accepted=accepted,excluded_reserved=reserved,cases={k:A['cases'][k] for k in keys},shards={k:[k] for k in keys})
P.pop('single_approved_retry',None)
needed={k for k in A['pins'] if '/' not in k}|{x for k in keys for x in [P['cases'][k]['file'],*P['cases'][k]['inputs']]}
P['pins']={k:A['pins'][k]for k in sorted(needed)};P['balanced_steps']={k:P['cases'][k]['live_steps']for k in keys}
P['source_only_status']='UNVERIFIED/HELD; no dispatch or claim; one exact source per independent native32 job, no 0245, root coordinates fresh reservation before runtime.'
P['whole_parent_candidates']={k:[{'target':x['target'],'original_leaves':x['original_leaves'],'missing_keys':[y['key']for y in x['missing']]} for x in f['nearest_source_only_priority'] if k in [y['key']for y in x['missing']] and set(y['key']for y in x['missing'])<=set(keys)]for k in keys}
P['failure_class']={k:next(x for g in f['major_children'].values()for x in g['missing']if x['key']==k)['status'] for k in keys}
b=(json.dumps(P,indent=2)+'\n').encode();Path('hf-priority8-plan.json').write_bytes(b);sha=hashlib.sha256(b).hexdigest()
s=Path('run-triplea-245-hf32-offline-no-aslimit.sh').read_text();s=s.replace('80d563f58e0c21a5593cd42a9756b58c7a8f4bc8ef362ba21de0554d7b1067d0',sha).replace('q7-triplea-activation-v1','q7-triplea-hf-priority8-source-only-v1')
old="assert G=={'shard_99':['tripa_0245']} and set(C)=={'tripa_0245'} and C['tripa_0245']['sha256']=='2cbe2758590831f2c0e0b3d067b227d5d93a1a53e4fcfbae5c2eef9b1ca8e791'"
assert old in s
s=s.replace(old,"assert G=="+repr(P['shards'])+" and set(C)=="+repr(set(keys))+"\nassert 'tripa_0245' not in C and all(len(v)==1 for v in G.values())")
s=s.replace("{x['target']for x in claims['local_active_or_reserved']}","{x['target'] if isinstance(x,dict) else x for x in claims['local_active_or_reserved']}").replace("and len(targets)==1","and len(targets)==8")
Path('run-triplea-hf-priority8.sh').write_text(s)
print(sha,hashlib.sha256(s.encode()).hexdigest())
