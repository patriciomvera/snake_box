import pathlib,json,hashlib,sys,subprocess,tempfile,zipfile,re
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');P=J('COHORT.json');O=J('ORIGINAL-CASES.json');S=J('SOURCE-cases.json');G=J('SOURCE-GROUPS.json');A=J('DEPTH4-CASE.json');L=J('PARTIAL-ACTUAL-AND-FAILURE.json');M=J('PATCH-MANIFEST.json')['cases'];keys=J('RUNTIME-KEYS.json')
assert g==P['cohort']=='32' and sha((p/'PATCH-MANIFEST.json').read_bytes())=='20fde62e4792cd5f56f2162754ae08314f9d66609074601eacd33146814b3ccc' and sha((p/'PARTIAL-ACTUAL-AND-FAILURE.json').read_bytes())=='5d84d4fcf5eb4342580d0cd16da3aaec88775b66438c7e170f076ce803dda283'
assert sha((p/'SOURCE-cases.json').read_bytes())==P['sourceCasesSHA'] and sha((p/'SOURCE-GROUPS.json').read_bytes())==P['sourceGroupsSHA'] and sha((p/'SOURCE-HANDOFF-MANIFEST.json').read_bytes())==P['sourceManifestSHA']
prefix=[r['key']for r in L['rows']];assert len(prefix)==L['actualAccepted']==4 and keys==[L['failure']['key']]+L['failure']['unbegun'] and len(keys)==36 and prefix+keys==P['keys']==G['eight_packet_cohorts'][g]['keys']
assert set(C)==set(keys) and set(O)==set(P['keys']) and set(A)==set(prefix)|{P['parent']} and not set(C)&set(A)
assert L['sourceRef']=='93b7409b5caeb6de7c4bdef0b5f544fa9ed6587b' and L['failure']['source']['sha']==O[keys[0]]['sha256'] and C[keys[0]]['sha256']!=O[keys[0]]['sha256']
members={f:h for h,f in (line.split(None,1)for line in (p/'SOURCE-SHA256SUMS').read_text().splitlines())};inv=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) \((\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))\)')
pat=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) (\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))')
for key,c in O.items():
 assert {a:b for a,b in c.items()if a not in ('requires','external_requires')}==S[key]
 for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256']):assert sha((p/f).read_bytes())==h==members[f]
 b=(p/c['file']).read_bytes()
 if key in prefix:assert A[key]==c and sha(b)==c['sha256']==members[c['file']];continue
 e=C[key];assert e['requires']==[r for r in c['requires']if r not in prefix] and e['external_requires']==c['external_requires']+[r for r in c['requires']if r in prefix] and set(e['requires'])<=set(keys[:keys.index(key)])
 if key in M:
  r=M[key];assert c['subgoals']==0 and r['terminal_only'] and r['inverse_exact'] and r['oldSHA256']==c['sha256']==members[c['file']] and r['newSHA256']==e['sha256']==sha(b)
  assert r['target']==c['target'] and r['ordered_source_ancestor_paths']==c['inputs'] and r['ordered_source_ancestor_SHA256']==c['ordered_proposed_ancestor_sha256']
  old,n=inv.subn(r'\1 \2',b.decode());new,m=pat.subn(r'\1 (\2)',old);assert n==m==r['inserted_parenthesis_pairs'] and sha(old.encode())==r['oldSHA256'] and new.encode()==b and len(b)==r['bytes']
  assert {a:v for a,v in e.items()if a not in ('requires','external_requires','sha256','bytes')}=={a:v for a,v in c.items()if a not in ('requires','external_requires','sha256','bytes')}
 else:
  assert sha(b)==c['sha256']==members[c['file']] and {a:v for a,v in e.items()if a not in ('requires','external_requires')}=={a:v for a,v in c.items()if a not in ('requires','external_requires')}
assert A[P['parent']]==S[P['parent']]
if mode=='--source-only':print('RESIDUAL_SOURCE_ONLY',g,len(keys),'WAIT_RAW_GATE');sys.exit(0)
pins=J('ACTUAL-PARENT-PINS.json');assert set(pins)==set(A)
for k,c in A.items():
 pin=pins[k];lf=pin['ledger'];assert sha((p/lf).read_bytes())==pin['ledgerSHA256'];ledger=J(lf);assert ledger['sourceRef']==pin['sourceRef'] and ledger['actualAccepted']==len(ledger['rows'])
 rows=[r for r in ledger['rows']if r['key']==k];assert len(rows)==1;r=rows[0]
 assert r['run']==pin['run'] and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==c['subgoals']
 assert r['orderedAncestors']==[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
 z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']==pin['zipSHA256']
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in r['rawSHA'].items():
   ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_EXTERNAL_ACTUAL',k,c['sha256'],flush=True)
print('COHORT_RESIDUAL_ACTUAL_PLAN',g,len(keys),keys[0],flush=True)
