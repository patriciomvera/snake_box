import pathlib,json,hashlib,re,sys
p,q=map(pathlib.Path,sys.argv[1:]);c=json.loads((p/'cases.json').read_text())['g9_037_parent'];h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();v=json.loads((q/'verdict.json').read_text());l=json.loads((q/'tests/lineage.json').read_text());a=json.loads((q/'tests/ancestors.json').read_text());expected=[h(p/f)for f in c['inputs']]
assert v['ok']and v['verdict']=='accepted'and v['file']==c['file']and v['problem']==pathlib.Path(c['file']).stem and len(v['hypotheses'])==2 and 'OMA guard: ok'in v['log']
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in s.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for s in axes)
assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and l['sha256']==c['sha256']==h(p/c['file'])and not l['present'] and a['ok']and len(a['checked'])==len(expected)+4
assert re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text())==expected
for line in (q/'checked.sha256').read_text().splitlines():
 d,f=line.split();assert h(q/f)==d
assert 'Client exit 0'in(q/'check.log').read_text()
print('Q7_C6_ACTUAL_NEW_PARENT_GATE',c['sha256'],h(q/'verdict.json'),flush=True)
