import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];assert key=='g33_075_new'
g=json.loads((p/'ACTUAL-CHILD-ROOT.json').read_text());r=p/'actual-new-root'
sha=lambda b:hashlib.sha256(b).hexdigest()
for f,h in g['raw_sha256'].items():assert sha((r/f).read_bytes())==h
v=json.loads((r/'verdict.json').read_text());l=json.loads((r/'tests/lineage.json').read_text());a=json.loads((r/'tests/ancestors.json').read_text())
assert v['ok'] and v['verdict']=='accepted' and len(v['hypotheses'])==2 and 'OMA guard: ok' in v['log']
axes=[x.strip()for x in re.search(r'depends on axioms: \[([^\]]*)\]',v['log']).group(1).split(',')]
assert set(axes)<={'propext','Classical.choice','Quot.sound'}
assert l['sha256']==g['root_sha256'] and not l['present'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert a['ok'] and len(a['checked'])==4+len(g['proposed_ancestry'])
h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',(r/'lint.log').read_text());assert h==g['proposed_ancestry']
for ln in (r/'checked.sha256').read_text().splitlines():
 h,f=ln.split();assert sha((r/f).read_bytes())==h
C=json.loads((p/'cases.json').read_text());P={x['path']:x['sha256']for x in json.loads((p/'PARENTS.json').read_text())}
c=C[key];assert c['sha256']==g['expected_child_sha256'] and [P[x]for x in c['inputs']]==g['proposed_ancestry']+[g['root_sha256']]
print('ACTUAL_COMPLEMENTARY_ROOT_CHILD_GATE_OK',g['root_sha256'],g['raw_sha256']['verdict.json'],flush=True)
