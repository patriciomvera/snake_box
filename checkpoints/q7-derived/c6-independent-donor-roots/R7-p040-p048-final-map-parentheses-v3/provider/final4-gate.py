import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');label=next(iter(C)).split('_')[1][1:];assert label in ('040','048') and list(C)==[f'r7_p{label}_{i:02}'for i in range(37,41)]
rootk={'040':'r7_p032_shared_depth4','048':'r7_p048_shared_depth4'}[label];assert set(R)=={'r7_independent_04',rootk,*[f'r7_p{label}_{i:02}'for i in range(1,37)]}
seen=set()
def rawcheck(k,r,z,zipsha,raw):
 c=R[k];assert k not in seen and H(z.read_bytes())==zipsha
 h=r.get('sourceSHA',r.get('sha256'));assert h==c['sha256'] and r['target']==c['target'] and r['file']==c['file'] and r['subgoals']==c['subgoals']
 order=r.get('ordered_proposed_ancestor_sha256',r.get('orderedAncestors'));assert order in (c['ordered_proposed_ancestor_sha256'],[[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(file=pathlib.Path(f).name,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])])
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in raw.items():
   ns=[n for n in zz.namelist()if n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 seen.add(k)
# 7th proposed ancestor before cohort: independently accepted global04; earlier 3 inherited-only, other historical3 checked by independent-gate.
d=J('ACTUAL-GLOBAL04.json');assert d['sourceRef']=='ef4085ce2d1e7fe897b8631604d549e97825601c';k='r7_independent_04';r=next(x for x in d['rows']if x['key']==k);assert r['run']==52568502924 and r['artifact']==18164258449 and r['guard'];rawcheck(k,r,p/'GLOBAL04.zip',r['zipSHA'],r['raw'])
d=J('ACTUAL-DEPTH4.json');r=d['rows'][0];assert r['key']==rootk and r['run']==52572155523 and r['artifact']=={'040':18164329990,'048':18165658899}[label] and r.get('sourceRef',d.get('sourceRef'))=={'040':'4809dca0c2c8b9e71d8eb52bdcac2df27b595edc','048':'6aa1853673788570ac01d1517ba88e59736be883'}[label] and r['guard'];rawcheck(rootk,r,p/'DEPTH4.zip',r['zipSHA'],r.get('raw',r.get('rawSHA')))
# Original accepted 01/02, rejected03 explicitly not accepted
d=J('ACTUAL-PREFIX.json');ref={'040':'c448ab6d6512ca1f36c0c82b1888a02887d36cc9','048':'6aa1853673788570ac01d1517ba88e59736be883'}[label];assert d['sourceRef']==ref and d['run']=={'040':52574395207,'048':52575700280}[label] and d['artifact']=={'040':18166754198,'048':18169286122}[label]
rows=d.get('accepted',d.get('results'));assert [k for k,r in rows.items()if r['verdict']=='accepted']==[f'r7_p{label}_01',f'r7_p{label}_02']
for k,r in rows.items():
 if r['verdict']=='accepted':rawcheck(k,r,p/'PREFIX.zip',d['zipSHA256'],r['raw'])
# New v2 accepted03..36 only, rejected37 must remain a candidate; 38..40 unbegun
d=J('ACTUAL-V2.json');assert d['sourceRef']==ref and d['overlayRef']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4' and d['run']=={'040':52578396629,'048':52579005654}[label] and d['artifact']=={'040':18171364383,'048':18173730026}[label]
assert [k for k,r in d['results'].items()if r['verdict']=='accepted']==[f'r7_p{label}_{i:02}'for i in range(3,37)] and d['results'][f'r7_p{label}_37']['verdict']=='rejected' and len(d['unbegun'])==3
for k,r in d['results'].items():
 if r['verdict']=='accepted':rawcheck(k,r,p/'V2.zip',d['zipSHA256'],r['raw'])
assert seen==set(R)
for k,c in C.items():
 assert c['subgoals']==0 and c['requires']==[] and len(c['inputs'])==10 and all(v['sha256'] in c['ordered_proposed_ancestor_sha256'] for v in [R['r7_independent_04'],R[rootk],R[f'r7_p{label}_01'],R[f'r7_p{label}_36']])
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('R7_FINAL4_STRICT_ACTUAL_PLAN',label,len(C),'strict prior',len(R),*C,flush=True)
