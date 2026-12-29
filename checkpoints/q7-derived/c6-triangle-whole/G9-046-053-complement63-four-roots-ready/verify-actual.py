import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text());assert len(R)==72 and len(P)==11 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]]
for r in R:
 q=p/'actual-receipts'/r['dir'];get=lambda f:(q/f).read_bytes()
 for f,h in r['raw_sha256'].items():assert hashlib.sha256(get(f)).hexdigest()==h
 v=json.loads(get('verdict.json'));assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
 l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and l['sha256']==r['source_sha256'] and not l['present']
 a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==4+len(r['ordered_ancestors'])
 assert re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode())==r['ordered_ancestors']
 assert 'Client exit 0' in get('check.log').decode()
 print('ACTUAL_G9_RANGE_PREREQUISITE',r['source_sha256'],hashlib.sha256(get('verdict.json')).hexdigest())





D={r['source_sha256']:r for r in R}
for key,c in C.items():
 Pk=[x for x in P if x['path'] in c['inputs']];assert c['inputs']==[x['path']for x in Pk] and len(Pk)==10
 assert D[Pk[-1]['sha256']]['ordered_ancestors']==[x['sha256']for x in Pk[:-1]]
assert set(x['sha256'] for x in P if x['sha256'] in D and x['sha256'][:8] in ('aaefe760','5ec193e3'))=={'aaefe76024294fd019b45d298f4cf113f63692011c459875a354e796d412e080','5ec193e377bf632a9bedc9b79160c37c6c5986eea91e0384f011f1e1f9c34daa'}
print('ACTUAL_BOTH_SUBROOTS_PRESENT')
