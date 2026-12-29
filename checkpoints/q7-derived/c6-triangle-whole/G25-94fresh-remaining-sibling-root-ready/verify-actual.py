import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());assert len(R)==25 and len(P)==12 and R[21]['source_sha256']==P[-1]['sha256'] and R[21]['ordered_ancestors']==[x['sha256']for x in P[:-1]] and all(a['sha256']in {r['source_sha256']for r in R} for a in P[2:])
for r in R:
 q=p/'actual-receipts'/r['dir'];get=lambda f:(q/f).read_bytes()
 for f,h in r['raw_sha256'].items():assert hashlib.sha256(get(f)).hexdigest()==h
 v=json.loads(get('verdict.json'));assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
 l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and l['sha256']==r['source_sha256'] and not l['present']
 a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==4+len(r['ordered_ancestors'])
 assert re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode())==r['ordered_ancestors']
 assert 'Client exit 0' in get('check.log').decode()
 print('ACTUAL_G25_PREREQUISITE',r['source_sha256'],hashlib.sha256(get('verdict.json')).hexdigest())

S=json.loads((p/'G25-94fresh-whole-packet-closure.json').read_text());C=json.loads((p/'cases.json').read_text())['G25_remaining_sibling_root'];assert S['actual_nodes']==3 and not S['dangling'] and S['remaining_parent_sibling_target']==C['target'];bydir={v['receipt']:v for v in S['nodes'].values()};assert set(bydir)=={r['dir']for r in R[-3:]} and all(bydir[r['dir']]['source_sha256']==r['source_sha256'] and bydir[r['dir']]['verdict_sha256']==r['raw_sha256']['verdict.json']for r in R[-3:])
