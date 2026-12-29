import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');assert len(C)==1;k=next(iter(C));root=C[k];G=J('ROOT-READINESS.json');P=J('PARENT-CASES.json')
assert root['sha256']==G['sourceSHA'] and root['file']==G['file'] and root['target']==G['target'] and root['subgoals']==2 and list(P)==G['globalRootKeys']
assert len(root['inputs'])==7 and root['ordered_proposed_ancestor_sha256'][-1]==G['requiresStrictActualEighthSHA']
for f,h in zip(root['inputs']+[root['file']],root['ordered_proposed_ancestor_sha256']+[root['sha256']]):assert sha((p/f).read_bytes())==h
ledgers=[(z,J(z.name))for z in p.glob('ACTUAL-*.json')]
for key,c in P.items():
 rows=[(z,d,r)for z,d in ledgers for r in d['rows']if r['key']==key]
 assert len(rows)==1,(key,len(rows));z,d,r=rows[0]
 immediate=key in ('r7_independent_00','r7_independent_01','r7_independent_04')
 run=52568502924 if immediate else 52572446331
 sourceref='ef4085ce2d1e7fe897b8631604d549e97825601c'if immediate else '0d57506bff70f2bd4abbc6201e2ffb344ef91fd3'
 assert r.get('sourceRef',d.get('sourceRef')) in (sourceref,'a2423ec614a91edb79967508cde6e8451dbc5b71') and r['run']==run and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==2 and set(r['axes'])<={'propext','Classical.choice','Quot.sound'}
 assert r['orderedAncestors'] in ([[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(file=pathlib.Path(f).name,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])])
 j=root['ordered_proposed_ancestor_sha256'].index(c['sha256'])
 assert c['file']==root['inputs'][j] and c['ordered_proposed_ancestor_sha256']==root['ordered_proposed_ancestor_sha256'][:j]
 expected=(pathlib.Path(root['inputs'][j+1]).stem.removesuffix('.R1') if j<6 else root['target'])
 assert expected in r['expectedChildren'],(key,expected)
 zz=p/f'provider-{r["artifact"]}.zip';assert sha(zz.read_bytes())==r['zipSHA']
 with zipfile.ZipFile(zz)as q,tempfile.TemporaryDirectory()as tmp:
  t=pathlib.Path(tmp);assert q.testzip() is None
  for f,h in r['raw'].items():
   ns=[n for n in q.namelist()if n.endswith('/'+key+'/'+f)];assert len(ns)==1;b=q.read(ns[0]);assert sha(b)==h;dest=t/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(t)],check=True)
 print('STRICT_PARENT',key,c['sha256'],flush=True)
print('R7_DEPTH4_ACTUAL_PLAN',k,root['sha256'],flush=True)
