import hashlib,json,pathlib,shutil,subprocess,sys
idx,transport,base,p,oma=map(pathlib.Path,sys.argv[1:6]);label=sys.argv[6];mode=sys.argv[7]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();J=lambda f:json.loads(f.read_bytes())
assert sha(idx)=='8f2d0f106408a46866bb48c394e4d3435fcc6db70d0cf6f2c971403e9faf793e'
G=J(idx)['depth4Groups'];g=next(g for g in G[2:]if any(f"{c['packetRange'][0]:03}"==label for c in g['cohorts']));co=next(c for c in g['cohorts']if f"{c['packetRange'][0]:03}"==label)
first=f"{g['cohorts'][0]['packetRange'][0]:03}";rootk=f'r7_p{first}_shared_depth4';assert (base/'cases.json').exists()
C=J(base/'cases.json');assert set(C)=={rootk}; root=C[rootk];assert root['sha256']==g['sourceSHA']
p.mkdir();shutil.copytree(base,p,dirs_exist_ok=True)
src=transport/pathlib.Path(co['sourcePath']).name;assert sha(src/'EXACT-HANDOFF.json')==co['handoffSHA'] and sha(src/'PARTS-MANIFEST.json')==co['partsManifestSHA']
dest=p/'extract';subprocess.run([sys.executable,'-I',str(transport/'public-source-parts.py' if (transport/'public-source-parts.py').exists() else transport.parent/'public-source-parts.py'),'verify',str(src),str(dest)],check=True)
h=J(dest/'EXACT-HANDOFF.json');assert len(h['cases'])==co['sourceScopes'] and h['packetRange']==co['packetRange']
shared={'104':('104','96398fef'),'108':('104','96398fef'),'160':('160','d2e51c6b'),'164':('160','d2e51c6b'),'232':('232','a8108415'),'236':('232','a8108415')}
assert mode in ('hot','depth5')
if mode=='depth5':assert label in ('104','160','232')
R={rootk:root};seen={root['sha256']:rootk};N={};ext={rootk};m=shared.get(label)
for j,(id,r) in enumerate(h['cases'].items()):
 f=r['file'];b=dest/f;assert sha(b)==r['sha256'] and b.stat().st_size==r['bytes'] and r['status']=='SOURCE_ONLY_NOT_ACCEPTED'
 if j==0:assert r['sha256']==root['sha256'];continue
 k=f'r7_p{label}_{j:02}'
 external=m and r['sha256'].startswith(m[1]);k=f'r7_p{m[0]}_shared_depth5'if external else k
 fs=[];hs=[];req=[]
 for a in r['orderedInputs']:
  ff=a['path'];hh=a['sha256'];z=(dest if a['ref']=='THIS_SOURCE_COHORT' else p)/ff
  assert sha(z)==hh
  if a['ref']=='THIS_SOURCE_COHORT':assert hh in seen;req.append(seen[hh])
  if fs:assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in z.read_bytes()
  fs.append(ff);hs.append(hh)
 assert root['sha256'] in hs and ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in b.read_bytes()
 assert f==('reductions/'+r['target']+'.R1.lean' if r['subgoals'] else 'proofs/'+r['target']+'.lean')
 out=p/f;out.parent.mkdir(exist_ok=True,parents=True)
 if out.exists():assert out.read_bytes()==b.read_bytes()
 else:shutil.copyfile(b,out)
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(out)],check=True,stdout=subprocess.DEVNULL)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',f],cwd=oma,text=True).splitlines()
 assert f in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 row={x:r[x]for x in ('target','file','sha256','subgoals')};row.update(inputs=fs,ordered_proposed_ancestor_sha256=hs,requires=[q for q in req if q not in ext]);seen[r['sha256']]=k
 if external:
  assert j==1 and row['subgoals'] in (2,3,4) and row['requires']==[]
  if mode=='depth5': N[k]=row;break
  R[k]=row;ext.add(k)
 elif mode=='hot':N[k]=row
 else:raise AssertionError('expected shared depth5 as first descendant')
assert set(N).isdisjoint(R) and (len(N)==1 if mode=='depth5' else len(N)==co['sourceScopes']-len(R))
if mode=='hot':assert len(R)==(2 if m else 1)
seen=set()
for k,c in N.items():assert set(c['requires'])<=seen;seen.add(k)
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
(p/'cases.json').write_text(json.dumps(N,indent=2)+'\n')
(p/'HOT-COHORT.json').write_text(json.dumps(co,indent=2)+'\n')
shutil.rmtree(dest)
print('R7_HOT_SOURCE_ONLY_PLAN',label,mode,len(N),'external',*R,flush=True)
