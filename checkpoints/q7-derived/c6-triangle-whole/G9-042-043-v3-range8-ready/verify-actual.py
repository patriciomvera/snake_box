import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text())['g9_042_range_h1'];assert len(R)==44 and len(P)==15 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]]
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




D={r['source_sha256']:r for r in R};A={a['path']:a['sha256']for a in P};C=json.loads((p/'cases.json').read_text());assert all(A[c['inputs'][-1]]in D and D[A[c['inputs'][-1]]]['ordered_ancestors']==[A[f]for f in c['inputs'][:-1]] for c in C.values()) and D[P[10]['sha256']]['ordered_ancestors']==[a['sha256']for a in P[:10]]
S=json.loads((p/'G9-032-036-whole-31-closure.json').read_text());assert S['actual_nodes']==31 and not S['dangling'];bydir={v['receipt']:v for v in S['nodes'].values()};assert set(bydir)=={r['dir']for r in R[6:37]}
for r in R[6:37]:
 v=bydir[r['dir']];assert v['source_sha256']==r['source_sha256'] and v['verdict_sha256']==r['raw_sha256']['verdict.json']
