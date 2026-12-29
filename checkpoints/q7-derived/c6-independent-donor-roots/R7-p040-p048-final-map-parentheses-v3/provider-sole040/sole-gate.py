import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');label=next(iter(C)).split('_')[1][1:];assert label=='040' and list(C)==['r7_p040_40']
rootk={'040':'r7_p032_shared_depth4','048':'r7_p048_shared_depth4'}[label];assert set(R)=={'r7_independent_04',rootk,*[f'r7_p{label}_{i:02}'for i in range(1,40)]}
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
# Three final siblings accepted, sole40 had no kernel verdict after provider's truncated 581s window.
d=J('ACTUAL-V3.json');F=J('WHOLE40-SOLE40-FRONTIER.json');key='r7_p040_40'
assert H((p/'ACTUAL-V3.json').read_bytes())=='dd38c6b5ac6b7a2ab004aeda9b457d1f9e6fb369b165138b97c3b67bf8e3c785' and H((p/'WHOLE40-SOLE40-FRONTIER.json').read_bytes())=='177d2eb53f78fdc15251dbb2c99ff2257fb4010676257a405db7de5c2ee3bd01'
assert d['run']==52588610831 and d['job']==162723921220 and d['artifact']==18181981118 and d['sourceManifest']=='c6deb212e8849fb90db3a09ea9c441ae91958e65' and d['strictAccepted']==3 and d['failed']==key and d['failedCheckerWindowSeconds']==581.065
assert list(d['results'])==[f'r7_p040_{i}'for i in range(37,41)] and d['results'][key]['verdict']=='absent' and d['results'][key]['status']=='CHECKER_STARTED_PROVIDER_STEP_TIMEOUT' and not d['results'][key]['guard']
for k,r in d['results'].items():
 if k!=key:
  assert r['verdict']=='accepted' and r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'}
  rawcheck(k,r,p/'V3.zip',d['archiveSHA256'],r['raw'])
 else:
  assert all(r[a]==v for a,v in C[k].items()) and 'verdict.json' not in r['raw'] and 'checked.sha256' not in r['raw']
  with zipfile.ZipFile(p/'V3.zip') as zz:
   assert zz.testzip() is None
   for f,h in r['raw'].items():
    ns=[n for n in zz.namelist() if n==k+'/'+f or n.endswith('/'+k+'/'+f)]; assert len(ns)==1 and H(zz.read(ns[0]))==h
   assert not any(n.endswith('/'+k+'/verdict.json') or n.endswith('/'+k+'/checked.sha256') for n in zz.namelist())
assert F['strictActual']==39 and F['sourceCount']==40 and F['edges']==39 and F['missing']==[key] and F['noOtherRequiredWithinCohort'] and F['conditionalRootOnly'] and F['originalCredit']==0
assert F['externalParentSHA']==R[rootk]['sha256'] and F['rootSHA']==R['r7_p040_01']['sha256'] and F['missingSourceSHA']==C[key]['sha256'] and F['missingOrdered']==C[key]['ordered_proposed_ancestor_sha256']
assert set(F['nodes'])=={f'r7_p040_{i:02}'for i in range(1,41)}
for k,v in F['nodes'].items():
 c=(C if k==key else R)[k];assert v['sourceSHA']==c['sha256'] and v['target']==c['target'] and v['subgoals']==c['subgoals'] and v['ordered']==c['ordered_proposed_ancestor_sha256'] and v['verdict']==('absent' if k==key else 'accepted')
for u,v in F['edgeList']:
 assert F['nodes'][u]['sourceSHA']==F['nodes'][v]['ordered'][-1]
assert len({v for u,v in F['edgeList']})==39
assert seen==set(R)
for k,c in C.items():
 assert c['subgoals']==0 and c['requires']==[] and len(c['inputs'])==10 and all(v['sha256'] in c['ordered_proposed_ancestor_sha256'] for v in [R['r7_independent_04'],R[rootk],R[f'r7_p{label}_01'],R[f'r7_p{label}_36']])
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('R7_SOLE40_STRICT_ACTUAL_PLAN',label,len(C),'strict prior',len(R),*C,flush=True)
