import json,sys,pathlib,re,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];q=pathlib.Path(sys.argv[3]);sha=lambda b:hashlib.sha256(b).hexdigest()
c=json.loads((p/('IMMEDIATE-CASES.json' if key in json.loads((p/'IMMEDIATE-CASES.json').read_bytes()) else 'cases.json')).read_bytes())[key];v=json.loads((q/'verdict.json').read_bytes()); l=json.loads((q/'tests/lineage.json').read_bytes()); t=json.loads((q/'tests/lint.json').read_bytes());a=json.loads((q/'tests/ancestors.json').read_bytes())
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
assert l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and a['ok']
assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(f)==t.get(f)for f in ('file','target','imports','theorem','hypotheses','prerequisite','type','polarity'))
assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==c['ordered_proposed_ancestor_sha256']
assert len(a['checked'])==len(c['inputs'])+4 and a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])]
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(z.strip()for z in ax.split(',')if z.strip())<={'propext','Classical.choice','Quot.sound'}for ax in axes)
for line in (q/'checked.sha256').read_text().splitlines():
 h,f=line.split(None,1);assert sha((q/f.strip()).read_bytes())==h
print('STRICT_G33_DESC_ACTUAL',key,c['sha256'],sha((q/'verdict.json').read_bytes()),flush=True)
