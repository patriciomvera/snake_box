import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess,re
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
R=J('ROOT-CASE.json');assert len(R)==1;k=next(iter(R));root=R[k];C=J('cases.json');assert k not in C and len(C)==40 and k in ('r7_p032_shared_depth4','r7_p048_shared_depth4')
stage,job=({'r7_p032_shared_depth4':('4809dca0c2c8b9e71d8eb52bdcac2df27b595edc',162666791526),'r7_p048_shared_depth4':('6aa1853673788570ac01d1517ba88e59736be883',162666790995)})[k]
d=J('ACTUAL-DEPTH4.json');r=[x for x in d['rows']if x['key']==k];assert len(r)==1;r=r[0]
assert r['run']==52572155523 and r['job']==job and r.get('sourceRef',d.get('sourceRef')) in ('7ce7a598ec09da37fb45756bf0f7b68c4f64eaed',stage) and r['sourceSHA']==root['sha256'] and r['guard'] and r['subgoals']==2
assert r['orderedAncestors'] in ([dict(path=f,sha256=h)for f,h in zip(root['inputs'],root['ordered_proposed_ancestor_sha256'])],[dict(file=pathlib.Path(f).name,sha256=h)for f,h in zip(root['inputs'],root['ordered_proposed_ancestor_sha256'])])
assert set(r['expectedChildren'])=={root['file'].removeprefix('reductions/').removesuffix('.lean')+'.H1',root['file'].removeprefix('reductions/').removesuffix('.lean')+'.H2'}
z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r.get('rawSHA',r.get('raw')).items():
  ns=[x for x in zz.namelist()if x.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
seen={}
for key,c in C.items():
 assert key not in seen and c['target']!=root['target'] and root['sha256'] in c['ordered_proposed_ancestor_sha256']
 expected={x for x,v in seen.items()if v['sha256'] in c['ordered_proposed_ancestor_sha256']}
 assert set(c['requires'])==expected
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert sha((p/f).read_bytes())==h
 seen[key]=c
print('R7_HOT_ACTUAL_PLAN',k,root['sha256'],*C,flush=True)
