import pathlib,json,hashlib,sys,subprocess,tempfile,zipfile,re
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');O=J('ORIGINAL-CASES.json');M0=J('PATCH-MANIFEST.json')['cases'];OV=J('OVERLAY-PIN.json');assert sha((p/'PATCH-MANIFEST.json').read_bytes())==OV['manifestSHA'] and OV['ref']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4';assert set(OV['keys'])==set(C)&set(M0);P=J('COHORT.json');S=J('SOURCE-cases.json');G=J('SOURCE-GROUPS.json');A=J('DEPTH4-CASE.json');assert g==P['cohort'] and sha((p/'SOURCE-cases.json').read_bytes())==P['sourceCasesSHA'] and sha((p/'SOURCE-GROUPS.json').read_bytes())==P['sourceGroupsSHA'] and sha((p/'SOURCE-HANDOFF-MANIFEST.json').read_bytes())==P['sourceManifestSHA']
keys=P['keys'];assert len(keys)==len(set(keys))==len(C) and set(keys)==set(C) and keys[0]==P['root'] and not set(keys)&set(G['depth4_roots']) and not set(keys)&set(A)
if g in G['eight_packet_cohorts']:
 v=G['eight_packet_cohorts'][g];assert keys==v['keys'] and P['root']==v['rootKey'] and P['parent']==v.get('depth4ParentKey',v.get('priorParentKey'))
else:
 assert g=='split-'+keys[0] and len(keys)==1 and keys[0] not in {k for v in G['eight_packet_cohorts'].values()for k in v['keys']} and P['parent'] in G['depth4_roots']
if P['zipSHA']:
 M=J('PARTS-MANIFEST.json');assert sha((p/'PARTS-MANIFEST.json').read_bytes())==P['partsManifestSHA'] and M['zipSHA256']==P['zipSHA'];members={r['path']:r for r in M['members']}
else:
 members={f:dict(sha256=h)for h,f in (line.split(None,1)for line in (p/'SOURCE-SHA256SUMS').read_text().splitlines())}
fs={}
hs={c['sha256']:k for k,c in S.items()};assert P['parent'] in A and A[P['parent']]['sha256']==P['parentSHA']
for i,k in enumerate(keys):
 c=C[k];old=O[k];assert {a:b for a,b in old.items()if a not in ('requires','external_requires')}==S[k];assert {a:b for a,b in c.items()if a not in ('sha256','bytes')}=={a:b for a,b in old.items()if a not in ('sha256','bytes')}
 deps=[hs[h]for h in c['ordered_proposed_ancestor_sha256']if h in hs];assert c['requires']==[x for x in deps if x in C] and c['external_requires']==[x for x in deps if x not in C] and set(c['requires'])<=set(keys[:i]) and set(c['external_requires'])==set(A)
 assert c['file']==('reductions/'+c['target']+'.R1.lean'if c['subgoals']else 'proofs/'+c['target']+'.lean')
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):
  b=(p/f).read_bytes()
  if f==c['file'] and k in M0:
   r=M0[k];assert c['subgoals']==0 and r['terminal_only'] and r['inverse_exact'] and r['oldSHA256']==old['sha256']==members[f]['sha256'] and r['newSHA256']==h==sha(b)
   assert r['target']==c['target'] and r['ordered_source_ancestor_paths']==c['inputs'] and r['ordered_source_ancestor_SHA256']==c['ordered_proposed_ancestor_sha256']
   inv=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) \((\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))\)')
   pat=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) (\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))')
   orig,n=inv.subn(r'\1 \2',b.decode());new,m=pat.subn(r'\1 (\2)',orig);assert n==m==r['inserted_parenthesis_pairs'] and sha(orig.encode())==r['oldSHA256'] and new.encode()==b and len(b)==r['bytes'];fs[f]=r['oldSHA256']
  else:assert sha(b)==h==members[f]['sha256'];fs[f]=h
 for f,prev in zip(c['inputs'][1:]+[c['file']],c['inputs']):
  assert ('import OMAReductions.R_'+pathlib.Path(prev).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
assert fs==P['sourceFiles'] and all(A[k]==S[k]for k in A)
if mode=='--source-only':print('COHORT_SOURCE_ONLY',g,len(keys),'WAIT_ACTUAL',*A);sys.exit(0)
# Require exact immutable actual ledger pin and raw ZIP for every named prerequisite.
pins=J('ACTUAL-PARENT-PINS.json');assert set(pins)==set(A)
for k,c in A.items():
 pin=pins[k];ledgerfile=pin['ledger'];assert sha((p/ledgerfile).read_bytes())==pin['ledgerSHA256'];ledger=J(ledgerfile)
 assert ledger['sourceRef']==pin['sourceRef'] and (ledger.get('status')=='ACTUAL_ACCEPTED_ONLY' or ledger.get('actualAccepted')==len(ledger['rows']))
 rows=[r for r in ledger['rows']if r['key']==k];assert len(rows)==1;r=rows[0]
 assert r['run']==pin['run'] and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==c['subgoals']
 assert r['orderedAncestors'] in ([[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])])
 assert set(r['expectedChildren'])=={pathlib.Path(c['file']).stem+f'.H{i}'for i in range(1,c['subgoals']+1)}
 z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']==pin['zipSHA256']
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in (r.get('raw') or r['rawSHA']).items():
   ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_EXTERNAL_ACTUAL',k,c['sha256'],flush=True)
print('COHORT_ACTUAL_PLAN',g,len(keys),P['root'],flush=True)
