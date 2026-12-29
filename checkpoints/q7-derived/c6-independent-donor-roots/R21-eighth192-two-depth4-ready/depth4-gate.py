import pathlib,json,hashlib,sys,subprocess,tempfile,zipfile
p=pathlib.Path(sys.argv[1]);k=sys.argv[2];mode=sys.argv[3]if len(sys.argv)>3 else '--actual';assert mode in ('--source-only','--actual');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');A=J('ANCESTOR-CASES.json');P=J('TRANSPORT-PINS.json');M=J('PARTS-MANIFEST.json');S=J('SOURCE-cases.json');G=J('SOURCE-GROUPS.json');H=J('SOURCE-HANDOFF-MANIFEST.json')
assert sha((p/'PARTS-MANIFEST.json').read_bytes())==P['partsManifestSHA'] and M['zipSHA256']==P['zipSHA'] and sha((p/'SOURCE-cases.json').read_bytes())==P['sourceCasesSHA'] and sha((p/'SOURCE-GROUPS.json').read_bytes())==P['sourceGroupSHA'] and sha((p/'SOURCE-HANDOFF-MANIFEST.json').read_bytes())==P['sourceManifestSHA']
assert set(C)==set(P['keys'])==set(G['depth4_roots']) and len(C)==2 and k in C
parent=P['parent']; par=A[parent];assert H['canonical_root']['key']==parent and H['canonical_root']['source_sha256']==par['sha256']
members={r['path']:r for r in M['members']}
for f,row in P['selected'].items():
 assert row==members[f];b=(p/f).read_bytes();assert sha(b)==row['sha256'] and len(b)==row['bytes']
for key,c in C.items():
 assert {x:y for x,y in c.items()if x not in ('requires','external_requires')}==S[key] and c['requires']==[] and c['external_requires']==[parent]
 assert c['inputs']==par['inputs']+[par['file']] and c['ordered_proposed_ancestor_sha256']==par['ordered_proposed_ancestor_sha256']+[par['sha256']]
 assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
 assert set(c['inputs']+[c['file']])<=set(P['selected'])
 assert len(c['inputs'])==7 and all(sha((p/f).read_bytes())==h for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]))
 assert ('import OMAReductions.R_'+pathlib.Path(par['file']).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
assert set(A)=={key for key,c in A.items()if c['sha256']in next(iter(C.values()))['ordered_proposed_ancestor_sha256']} and not set(C)&set(A)
def strict(ledger,key,run,ref):
 c=A[key];assert ledger['sourceRef']==ref and (ledger.get('status')=='ACTUAL_ACCEPTED_ONLY' or ledger.get('actualAccepted')==len(ledger['rows']))
 r=[x for x in ledger['rows']if x['key']==key];assert len(r)==1;r=r[0]
 assert r['run']==run and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==2
 assert r['orderedAncestors'] in ([[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])])
 assert set(r['expectedChildren'])=={pathlib.Path(c['file']).stem+'.H1',pathlib.Path(c['file']).stem+'.H2'}
 z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in (r.get('raw')or r['rawSHA']).items():
   ns=[n for n in zz.namelist()if n.endswith('/'+key+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(q)],check=True)
 print('STRICT_PARENT_ACTUAL',key,c['sha256'],flush=True)
immediate={key for key in A if key.endswith(('_00','_01'))};assert len(immediate)==1
for key in immediate:strict(J('ACTUAL-IMMEDIATE.json'),key,52568507485,'e4909ec5bb054e9fd45da30653b2a1672db91fbc')
pending=set(A)-immediate;assert parent in pending
if mode=='--source-only':print('DEPTH4_SOURCE_ONLY',k,'WAIT_ACTUAL',*sorted(pending));sys.exit(0)
for key in sorted(pending,key=lambda x:len(A[x]['inputs'])):strict(J('ACTUAL-DEPENDENT.json'),key,52572452631,'fccaf054ca309a8ea3693f3f658d9f6dd6712502')
print('DEPTH4_ACTUAL_PLAN',k,C[k]['sha256'],parent,flush=True)
