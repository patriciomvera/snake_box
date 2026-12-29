import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text());P=json.loads((p/'PARENTS.json').read_text());C=json.loads((p/'cases.json').read_text());assert len(R)==16 and len(P)==39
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







A={r['source_sha256'] for r in R};Q={r['sha256']:r for r in P};assert len(A)==16 and A <= Q.keys()
G=json.loads((p/'GROUPS.json').read_text());assert len(G)==6 and sum(map(len,G.values()))==35
assert len(set(k for g in G.values()for k in g))==len(C)==35
X={r['sha256']for r in P if r['path'].startswith('parents/')}
for group,keys in G.items():
 have=A|X
 for k in keys:
  c=C[k];pp=[r for r in P if r['path'] in c['inputs']]
  assert [r['path']for r in pp]==c['inputs'] and all(r['sha256']in have for r in pp)
  have.add(c['sha256'])
print('ACTUAL_G9_V6_COHERENT_EXTERNAL_PREREQUISITES_PRESENT')
