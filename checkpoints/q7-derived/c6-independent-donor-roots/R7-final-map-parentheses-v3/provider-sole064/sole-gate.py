import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');label=next(iter(C)).split('_')[1][1:];assert label=='064' and list(C)==['r7_p064_40']
rk='r7_p064_shared_depth4';assert set(R)=={rk,*[f'r7_p{label}_{i:02}'for i in range(1,40)]}
seen=set()
def check(k,r,z,sha):
 c=R[k]; assert k not in seen and H(z.read_bytes())==sha and r['verdict']=='accepted' and (k==rk or (r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'}))
 assert all(c[x]==r[x]for x in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 with zipfile.ZipFile(z) as zz,tempfile.TemporaryDirectory() as t:
  q=pathlib.Path(t);assert zz.testzip() is None
  for f,h in r['raw'].items():
   ns=[n for n in zz.namelist()if n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 seen.add(k)
d=J('ACTUAL-DEPTH4.json');assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==52576000683 and d['artifact']==18169422406 and set(d['results'])=={rk}
check(rk,d['results'][rk],p/'DEPTH4.zip',d['zipSHA256'])
d=J('ACTUAL-PREFIX.json');assert d['run']==52579386428 and d['artifact']=={'064':18173282073,'072':18173640805}[label] and d['overlayRef']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4'
assert [k for k,r in d['results'].items()if r['verdict']=='accepted']==[f'r7_p{label}_{i:02}'for i in range(1,37)] and d['results'][f'r7_p{label}_37']['verdict']=='rejected' and d['unbegun']==[f'r7_p{label}_{i:02}'for i in range(38,41)]
for k,r in d['results'].items():
 if r['verdict']=='accepted':check(k,r,p/'PREFIX.zip',d['zipSHA256'])
# Three final siblings accepted, sole40 had no kernel verdict after provider's truncated 581s window.
d=J('ACTUAL-V3.json');F=J('WHOLE40-SOLE40-FRONTIER.json');key='r7_p064_40'
assert H((p/'ACTUAL-V3.json').read_bytes())=='c87d2144c216a6def47304ecf790d13fc07034cb1c2220309c97094d466e7995' and H((p/'WHOLE40-SOLE40-FRONTIER.json').read_bytes())=='1b3cce03bfaf37f2bd9a1581b52a1d1c521ec6e876c7c787d6ad8a445461f1e9'
assert d['run']==52590342789 and d['job']==162729907784 and d['artifact']==18181992813 and d['sourceManifest']=='1c56242d4dfef49efea4f24c84a5feb41c6bc1d9' and d['strictAccepted']==3 and d['failed']==key and d['failedCheckerWindowSeconds']==875.143
assert list(d['results'])==[f'r7_p064_{i}'for i in range(37,41)] and d['results'][key]['verdict']=='absent' and d['results'][key]['status']=='CHECKER_STARTED_PROVIDER_STEP_TIMEOUT' and not d['results'][key]['guard']
for k,r in d['results'].items():
 if k!=key:
  assert r['verdict']=='accepted' and r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'}
  check(k,r,p/'V3.zip',d['archiveSHA256'])
 else:
  assert all(r[a]==v for a,v in C[k].items()) and 'verdict.json' not in r['raw'] and 'checked.sha256' not in r['raw']
  with zipfile.ZipFile(p/'V3.zip') as zz:
   assert zz.testzip() is None
   for f,h in r['raw'].items():
    ns=[n for n in zz.namelist() if n==k+'/'+f or n.endswith('/'+k+'/'+f)]; assert len(ns)==1 and H(zz.read(ns[0]))==h
   assert not any(n.endswith('/'+k+'/verdict.json') or n.endswith('/'+k+'/checked.sha256') for n in zz.namelist())
assert F['strictActual']==39 and F['sourceCount']==40 and F['edges']==39 and F['missing']==[key] and F['noOtherRequiredWithinCohort'] and F['conditionalRootOnly'] and F['originalCredit']==0
assert F['externalParentSHA']==R[rk]['sha256'] and F['rootSHA']==R['r7_p064_01']['sha256'] and F['missingSourceSHA']==C[key]['sha256'] and F['missingOrdered']==C[key]['ordered_proposed_ancestor_sha256']
assert set(F['nodes'])=={f'r7_p064_{i:02}'for i in range(1,41)}
for k,v in F['nodes'].items():
 c=(C if k==key else R)[k];assert v['sourceSHA']==c['sha256'] and v['target']==c['target'] and v['subgoals']==c['subgoals'] and v['ordered']==c['ordered_proposed_ancestor_sha256'] and v['verdict']==('absent' if k==key else 'accepted')
for u,v in F['edgeList']:
 assert F['nodes'][u]['sourceSHA']==F['nodes'][v]['ordered'][-1]
assert len({v for u,v in F['edgeList']})==39
assert seen==set(R)
for k,c in C.items():
 assert c['subgoals']==0 and c['requires']==[] and len(c['inputs'])==10 and R[rk]['sha256'] in c['ordered_proposed_ancestor_sha256']
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('R7_SOLE40_STRICT_ACTUAL_PLAN',label,len(C),'strict prior',len(R),*C)
