import pathlib,json,hashlib,sys,subprocess,tempfile,zipfile
p=pathlib.Path(sys.argv[1]);k=sys.argv[2];mode=sys.argv[3] if len(sys.argv)>3 else '--actual';J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');I=J('IMMEDIATE-CASES.json');G=J('DEPTH4-SOURCE-GROUPS.json');S=J('DEPTH4-SOURCE-CASES.json');assert sha((p/'DEPTH4-SOURCE-MANIFEST.json').read_bytes())=='3ac4894fc2ecc7e15ce3430d54ad88bdd316b8cc99fd9fd161efa90cff7b0c7d'
assert set(C)==set(G['depth4_roots'])=={'r21_eighth032_000','r21_eighth032_001'} and k in C
key='r21_independent_04'; par=I[key]; assert par['sha256']=='d429669ff507c1d01eb264f71547f7e3aa79eb00bef700a0a6587098021bb7f7'
for x,c in C.items():
 assert {a:b for a,b in c.items()if a not in ('requires','external_requires')}==S[x] and c['requires']==[] and c['external_requires']==[key]
 assert c['inputs']==par['inputs']+[par['file']] and c['ordered_proposed_ancestor_sha256']==par['ordered_proposed_ancestor_sha256']+[par['sha256']]
 assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert sha((p/f).read_bytes())==h
 assert ('import OMAReductions.R_'+pathlib.Path(par['file']).stem.replace('.','_')+'\n').encode() in (p/c['file']).read_bytes()
subprocess.run([sys.executable,'-I',str(p/'independent-gate.py'),str(p),key],check=True)
if mode=='--source-only':print('C6_DEPTH4_SOURCE_ONLY',k,'WAIT_ACTUAL',key);sys.exit(0)
assert mode=='--actual';ledger=J('ACTUAL-IMMEDIATE.json'); r=[x for x in ledger['rows']if x['key']==key];assert len(r)==1;r=r[0]
assert r['run']==52568507485 and ledger['sourceRef']=='e4909ec5bb054e9fd45da30653b2a1672db91fbc' and r['sourceSHA']==par['sha256'] and r['guard'] and r['subgoals']==2
assert r['orderedAncestors']==[[f,h]for f,h in zip(par['inputs'],par['ordered_proposed_ancestor_sha256'])]
assert set(r['expectedChildren'])=={x['target']for x in C.values()}
z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r['raw'].items():
  ns=[n for n in zz.namelist()if n.endswith('/'+key+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(q)],check=True)
print('C6_DEPTH4_ACTUAL_PLAN',k,C[k]['sha256'],key,flush=True)
