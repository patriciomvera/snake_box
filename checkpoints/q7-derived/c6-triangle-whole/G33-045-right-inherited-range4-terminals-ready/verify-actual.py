import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());assert len(R)==13 and [r['source_sha256']for r in R[:7]]==[x['sha256']for x in P[2:9]] and R[8]['source_sha256']==P[-3]['sha256'] and R[9]['source_sha256']==P[-2]['sha256'] and R[-2]['source_sha256']==P[-1]['sha256'] and R[-1]['ordered_ancestors']==[x['sha256']for x in P[:-1]] and R[-2]['ordered_ancestors']==[x['sha256']for x in P[:-1]]
for r in R:
 q=p/'actual-receipts'/r['dir'];get=lambda f:(q/f).read_bytes()
 for f,h in r['raw_sha256'].items():assert hashlib.sha256(get(f)).hexdigest()==h
 v=json.loads(get('verdict.json'));assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
 l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and l['sha256']==r['source_sha256'] and not l['present']
 a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==4+len(r['ordered_ancestors'])
 assert re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode())==r['ordered_ancestors']
 assert 'Client exit 0' in get('check.log').decode()
 print('ACTUAL_G33_DIRECT_MAP_PREREQUISITE',r['source_sha256'],hashlib.sha256(get('verdict.json')).hexdigest())
