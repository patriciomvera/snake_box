import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text())['g9_034_common_parent'];assert len(R)==20 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]] and all(r['ordered_ancestors']==[x['sha256']for x in P]+[C['sha256']]for r in (R[6],R[13]))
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

seal1=json.loads((p/'G9-032-whole-packet-closure.json').read_text());seal2=json.loads((p/'G9-033-whole-packet-closure.json').read_text());assert seal1['closure_nodes']==7 and not seal1['missing_descendants'] and seal2['actual_nodes']==7 and not seal2['dangling'] and seal2['common_parent_source_sha256']==C['sha256']
for r in R[6:13]:
 q=seal1['checks'][r['dir']];assert q['source_sha256']==r['source_sha256'] and q['raw_sha256']==r['raw_sha256']
bydir={v['receipt']:v for v in seal2['nodes'].values()}
for r in R[13:]:
 q=bydir[r['dir']];assert q['source_sha256']==r['source_sha256'] and q['verdict_sha256']==r['raw_sha256']['verdict.json']
root=pathlib.Path(C['file']).stem
for j,i in [(6,1),(13,2)]:
 v=json.loads((p/'actual-receipts'/R[j]['dir']/'verdict.json').read_text());assert v['problem']==root+'.H'+str(i)+'.R1'
