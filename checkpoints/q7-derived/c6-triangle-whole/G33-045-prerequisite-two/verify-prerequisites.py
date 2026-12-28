import pathlib,json,re,hashlib,os,sys
p=pathlib.Path(sys.argv[1]);grp=sys.argv[2]
# No activation unless actual receipts have been sealed and explicitly pinned here.
q=json.loads((p/'QUARTER-PLAN.json').read_text())['quarters'][grp]
c=q['postorder'][0]
required=c['ordered_full_ancestor_shas'][6:11]
physical='527f75e38fc27c5f913a17d749bc91258829d642b186548b633015bf97fa9d75'
R=json.loads((p/'ACTUAL-PREREQUISITES.json').read_text())
assert set(R)=={'G33_lower_1','G33_lower_2','G33_upper_1','G33_upper_2'}
rows=R[grp]
assert [r['source_sha256'] for r in rows]==required+[physical]
for r in rows:
 assert re.fullmatch('[0-9a-f]{40}',r['ref']) and r['path'].startswith('checkpoints/q7-derived/c6-triangle-whole/')
 d=pathlib.Path(os.environ['Q7_G33_PREREQUISITE_DIR']).resolve()/pathlib.Path(r['path']).name
 M=json.loads((p/'RAW-RECEIPTS.json').read_text())[d.name]
 sha=lambda b:hashlib.sha256(b).hexdigest()
 def get(f):
  b=(d/f).read_bytes();assert sha(b)==M[f],(d,f)
  return b
 vb=get('verdict.json');assert sha(vb)==r['verdict_sha256'];v=json.loads(vb)
 assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log']
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log'])
 assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
 lin=json.loads(get('tests/lineage.json'));assert lin['sha256']==r['source_sha256'] and lin['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not lin['present']
 a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==4+len(r['proposed_ancestry'])
 h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode());assert h==r['proposed_ancestry']
 assert 'Client exit 0' in get('check.log').decode()
 print('ACTUAL_G33_QUARTER_PREREQUISITE',grp,r['source_sha256'],sha(vb),flush=True)
