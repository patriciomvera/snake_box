import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text())['g9_complement63_root'];assert len(R)==69 and len(P)==8 and [r['source_sha256']for r in R[:5]]==[x['sha256']for x in P[2:7]]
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





bydir={r['dir']:r for r in R}
S=json.loads((p/'G9-032-043-whole-common63-closure.json').read_text());assert S['actual_nodes']==63 and not S['dangling'] and S['root']==pathlib.Path(C['file']).stem.rsplit('.H2.R1',1)[0]+'.H1.R1'
top=bydir[S['nodes'][S['root']]['receipt']];assert top['ordered_ancestors']==[x['sha256']for x in P]
assert top['source_sha256']=='15da150a4b7ac8646da5b31572c3a17d0853d06f7fbd2b74f8cb2d39904f591b'
assert P[-1]['sha256']=='d8eb2f51f12f9e162768a13669256dcee7947a925caf290ddb9a42774cf64c7b'
for k,v in S['nodes'].items():
 r=bydir[v['receipt']];assert r['source_sha256']==v['source_sha256'] and r['raw_sha256']['verdict.json']==v['verdict_sha256']
seen=set()
def walk(k):
 assert k not in seen and k in S['nodes'];seen.add(k)
 for i in range(1,S['nodes'][k]['subgoals']+1):
  h=k+'.H'+str(i);walk(h if h in S['nodes'] else h+'.R1')
walk(S['root']);assert len(seen)==63
print('STRICT_ACTUAL_COMPLEMENT63_PREREQUISITE',len(seen))
