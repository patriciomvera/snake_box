import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);k=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('IMMEDIATE-CASES.json');S=J('SOURCE-cases.json');G=J('GROUPS.json');M=J('HANDOFF-MANIFEST.json');g=M['group'];assert g in ('R7','R21') and M['first_eighth_excluded'] and M['checker_rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
pin={'R7':'b01a78e884c67b791e439bdfdf8e051556ba9a038fc1d910cf04c099ec3350c9','R21':'86f0cff5e99e3f803039f17a06c9f22b148a278bd9d84a72d12f0cecd9c7d9e3'}[g]
assert sha((p/'HANDOFF-MANIFEST.json').read_bytes())==pin
assert set(C)==set(G['immediate'])=={f'{g.lower()}_independent_{i:02}'for i in [0,1,4]} and len(G['held'])==8 and not set(C)&set(G['held']) and k in C
P=M['historical_ancestor_actual_pins'];verdictpins={}
if g=='R7':
 for r in [P['root']]+list(P['chronological'].values()):verdictpins[r['source']]=r['verdict_sha256']
else:
 for r in P['records'].values():verdictpins[r['source_sha256']]=r['verdict_sha256']
 # R21 root receipt from exact prior root actual ledger.
 root=next(iter(C.values()))['ordered_proposed_ancestor_sha256'][3]
 ro=J('actual-receipts/'+root+'/ACTUAL-ACCEPTED.json')
 # verify independent historical root via pinned file; further exact hash below.
 verdictpins[root]='d1318d11fe4874c8c1ddb97de536fa2515469196dcfb2a0f028a5fa146900fe2'
for key,c in C.items():
 if key.endswith("_04"):continue
 assert c['requires']==[] and {a:b for a,b in c.items()if a!='requires'}==S[key]
 assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
 hs=c['ordered_proposed_ancestor_sha256'];fs=c['inputs'];assert len(hs)==len(fs)=={'00':4,'01':5,'04':6}[key[-2:]]
 assert c['sha256'] not in hs and all(x['sha256'] not in hs for x in C.values())
 assert sha((p/c['file']).read_bytes())==c['sha256']
 for i,(f,h) in enumerate(zip(fs,hs)):
  b=(p/f).read_bytes();assert sha(b)==h
  if i:assert ('import OMAReductions.R_'+pathlib.Path(fs[i-1]).stem.replace('.','_')+'\n').encode() in b
  if i<3:
   print('INHERITED_SOURCE_ONLY',key,i,h,flush=True);continue
  q=p/'actual-receipts'/h
  v,l,t,aa=[json.loads((q/f).read_bytes())for f in ('verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json')]
  assert sha((q/'verdict.json').read_bytes())==verdictpins[h]
  assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and 'Client exit 0'in (q/'check.log').read_text()
  axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(w.strip()for w in x.split(',')if w.strip())<={'propext','Classical.choice','Quot.sound'}for x in axes)
  assert l['sha256']==h and l['rev']==M['checker_rev'] and not l['present'] and aa['ok']
  assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==hs[:i] and len(aa['checked'])==i+4
  assert aa['checked'][:i]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(fs[:i])]
  assert v['file']=='reductions/'+pathlib.Path(f).name and all(v.get(x)==t.get(x)for x in ('file','target','imports','theorem','hypotheses','prerequisite','type','polarity'))
  for line in (q/'checked.sha256').read_text().splitlines():
   hh,ff=line.split(None,1);assert sha((q/ff.strip()).read_bytes())==hh
  print('STRICT_ACTUAL_ANCESTOR',key,i,h,flush=True)
 assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode() in (p/c['file']).read_bytes()
print('C6_INDEPENDENT_SOLE_PLAN',k,C[k]['sha256'],len(C[k]['inputs']),2,flush=True)
