import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);k='r7_p048_shared_depth4';sha=lambda b:hashlib.sha256(b).hexdigest();J=lambda f:json.loads((p/f).read_bytes())
C=J('cases.json');root=C[k];assert set(C)=={k} and root['sha256']=='f63ee7cc0fd6dd803459e9cbc88aa68bdc323bf588764258d85ee0ab8e414fde' and root['subgoals']==2 and len(root['inputs'])==7
c=J('IMMEDIATE-CASES.json')['r7_independent_04']
assert root['inputs']==c['inputs']+[c['file']] and root['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']]
for f,h in zip(root['inputs']+[root['file']],root['ordered_proposed_ancestor_sha256']+[root['sha256']]):
 assert sha((p/f).read_bytes())==h
# independently accepted provider artifact: immutable manifest and original ZIP, no status-only inference
d=J('ACTUAL-GLOBAL04.json');r=[x for x in d['rows']if x['key']=='r7_independent_04'];assert len(r)==1;r=r[0]
assert r['run']==52568502924 and r['sourceRef']=='ef4085ce2d1e7fe897b8631604d549e97825601c' and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==2
assert r['orderedAncestors']==[dict(file=pathlib.Path(f).name,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
assert root['target'] in r['expectedChildren']
zz=p/f'provider-{r["artifact"]}.zip';assert sha(zz.read_bytes())==r['zipSHA']
with zipfile.ZipFile(zz)as z,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert z.testzip() is None
 for f,h in r['raw'].items():
  ns=[n for n in z.namelist()if n.endswith('/r7_independent_04/'+f)];assert len(ns)==1;b=z.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),'r7_independent_04',str(q)],check=True)
print('R7_SHARED_DEPTH4_ACTUAL_PLAN',k,root['sha256'],flush=True)
