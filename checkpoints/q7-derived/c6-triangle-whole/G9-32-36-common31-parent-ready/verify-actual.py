import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text())['g9_038_common_parent'];assert len(R)==36 and len(P)==9 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]]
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


bydir={r['dir']:r for r in R};root=pathlib.Path(C['file']).stem;nodes={}
for i,name in enumerate(['G9-032-033-whole-common-parent-closure.json','G9-035-036-whole-common-parent-closure.json'],1):
 S=json.loads((p/name).read_text());assert S['actual_nodes']==15 and not S['dangling'] and S['root']==root+'.H'+str(i)+'.R1'
 assert S['root'] in S['nodes'];top=bydir[S['nodes'][S['root']]['receipt']];assert top['ordered_ancestors']==[x['sha256']for x in P]+[C['sha256']]
 for k,v in S['nodes'].items():
  r=bydir[v['receipt']];assert r['source_sha256']==v['source_sha256'] and r['raw_sha256']['verdict.json']==v['verdict_sha256'];assert k not in nodes;nodes[k]=v
assert len(nodes)==30
