import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());assert len(R)==16 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]] and R[6]['source_sha256']=='fa1dbfb0cbbce3915dc928d64e81819234ab1e397c6d629d4361f892130f0812' and R[6]['ordered_ancestors']==[x['sha256']for x in P[:-2]] and R[13]['source_sha256']==P[-2]['sha256'] and R[13]['ordered_ancestors']==[x['sha256']for x in P[:-2]] and R[-1]['source_sha256']==P[-1]['sha256'] and all(r['ordered_ancestors']==[x['sha256']for x in P[:-1]]for r in R[-2:])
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

seal=json.loads((p/'G9-032-whole-packet-closure.json').read_text());assert seal['closure_nodes']==7 and not seal['missing_descendants']
for r in R[6:13]:
 q=seal['checks'][r['dir']];assert q['source_sha256']==r['source_sha256'] and q['raw_sha256']==r['raw_sha256']
