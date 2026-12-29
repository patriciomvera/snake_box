import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('ROOT-CASE.json');assert len(C)==1
k,c=next(iter(C.items()));assert k in ('r7_canonical_h2_root','r21_canonical_h2_root')
a=J('SOURCE-AUDIT.json'); r=a['records'][0]; L=J('ROOT-LINT.json'); pin={x['sha']:x for x in J('FRONTIER-PINS.json')}
hs=c['ordered_proposed_ancestor_sha256']; paths=c['inputs']; assert hs==a['ordered_root_ancestors'] and len(paths)==len(hs)==24
assert c['sha256']==r['sha256'] and c['file']==r['path'] and c['target']==a['target'] and c['subgoals']==r['arity']==4
assert c['file']=='reductions/'+c['target']+'.R1.lean'
target,j=c['target'].rsplit('.H',1)
assert L['ok'] and L['file']==c['file'] and L['target']=='OMA.R_'+target.replace('.','_')+'.H'+j and L['prerequisite']=='reductions/'+target+'.lean' and len(L['hypotheses'])==4
for z,f in enumerate(paths):
 b=(p/f).read_bytes();assert sha(b)==hs[z]
 if z: assert ('import OMAReductions.R_'+pathlib.Path(paths[z-1]).stem.replace('.','_')+'\n').encode() in b
 b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and len(b)<=524288
 if z<3: print('INHERITED_SOURCE_ONLY',z,hs[z],flush=True);continue
 q=p/'actual-receipts'/hs[z];v=json.loads((q/'verdict.json').read_bytes());l=json.loads((q/'tests/lineage.json').read_bytes());aa=json.loads((q/'tests/ancestors.json').read_bytes());ll=json.loads((q/'tests/lint.json').read_bytes())
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(w.strip()for w in x.split(',')if w.strip())<={'propext','Classical.choice','Quot.sound'}for x in axes)
 assert l['sha256']==hs[z] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==hs[:z] and aa['ok'] and len(aa['checked'])==z+4
 assert aa['checked'][:z]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(paths[:z])]
 assert v['file']=='reductions/'+pathlib.Path(f).name and all(v.get(k)==ll.get(k)for k in ['file','target','imports','theorem','hypotheses','prerequisite','type','polarity'])
 for line in (q/'checked.sha256').read_text().splitlines():
  hh,ff=line.split(None,1);assert sha((q/ff.strip()).read_bytes())==hh
 if hs[z] in pin:
  m=pin[hs[z]]; assert sha((q/'verdict.json').read_bytes())==m['verdict']
  for ff,hh in m['raw'].items():assert sha((q/ff).read_bytes())==hh
 print('STRICT_ACTUAL_ANCESTOR',z,hs[z],flush=True)
assert ('import OMAReductions.R_'+pathlib.Path(paths[-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
assert hs[-1]==a['parent_source_sha256'] and hs[-1] in pin
print('SOLE_CANONICAL_ROOT_PLAN',k,c['sha256'],len(paths),c['subgoals'],flush=True)

