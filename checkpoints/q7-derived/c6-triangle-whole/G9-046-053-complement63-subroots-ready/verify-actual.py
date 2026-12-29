import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text())['g9_complement63_left'];assert len(R)==70 and len(P)==9 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]]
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





D={r['source_sha256']:r for r in R};assert P[-1]['sha256']=='7fc6a90a3782b2f66e88aa4cb30863695204c4bad48ba2de7aa9de007adfa3aa'
assert D[P[-1]['sha256']]['ordered_ancestors']==[x['sha256'] for x in P[:-1]]
S=json.loads((p/'G9-032-043-whole-common63-closure.json').read_text());assert S['actual_nodes']==63 and not S['dangling']
assert S['root']==pathlib.Path(P[-1]['path']).stem.rsplit('.H2.R1',1)[0]+'.H1.R1'
for k,v in S['nodes'].items():
 r=D[v['source_sha256']];assert r['dir']==v['receipt'] and r['raw_sha256']['verdict.json']==v['verdict_sha256']
print('ACTUAL_PARENT_AND_SIBLING63',P[-1]['sha256'])
