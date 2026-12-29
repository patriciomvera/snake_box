import hashlib,json,pathlib,shutil,subprocess,sys
idx,transport,base,p,oma=map(pathlib.Path,sys.argv[1:6]);label=sys.argv[6]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();J=lambda f:json.loads(f.read_bytes())
assert sha(idx)=='8f2d0f106408a46866bb48c394e4d3435fcc6db70d0cf6f2c971403e9faf793e'
G=J(idx)['depth4Groups'];assert len(G)==14
g=next(g for g in G[2:] if f"{g['cohorts'][0]['packetRange'][0]:03}"==label)
assert g['status']=='HELD_UNTIL_ACTUAL_PREREQUISITES' and g['orderedInputs'][-1]['sha256']==g['requiresStrictActualEighthSHA']
key=f'r7_p{label}_shared_depth4';p.mkdir()
def cp(a,b):
 b.parent.mkdir(parents=True,exist_ok=True)
 if b.exists():assert a.read_bytes()==b.read_bytes()
 else:shutil.copyfile(a,b)
for f in base.rglob('*'):
 if f.is_file() and not f.is_symlink():cp(f,p/f.relative_to(base))
P={**J(p/'IMMEDIATE-CASES.json'),**J(p/'cases.json')}
assert len(P)==11
root=dict(target=g['target'],file=g['file'],sha256=g['sourceSHA'],subgoals=2,inputs=[r['path']for r in g['orderedInputs']],ordered_proposed_ancestor_sha256=[r['sha256']for r in g['orderedInputs']],requires=[])
def verify_lint(f,path):
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(path)],check=True,stdout=subprocess.DEVNULL)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',f],cwd=oma,text=True).splitlines()
 assert f in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
assert subprocess.check_output(['git','-C',str(oma),'rev-parse','HEAD'],text=True).strip()=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
for j,co in enumerate(g['cohorts']):
 src=transport/pathlib.Path(co['sourcePath']).name
 assert sha(src/'EXACT-HANDOFF.json')==co['handoffSHA'] and sha(src/'PARTS-MANIFEST.json')==co['partsManifestSHA']
 m=J(src/'PARTS-MANIFEST.json'); assert m['zipSHA256']==co['zipSHA'] and len(m['members'])==co['exactMemberCount'] and len(m['parts'])==co['partCount']
 dest=p/f'extracted{j}'
 subprocess.run([sys.executable,'-I',str(transport/'public-source-parts.py' if (transport/'public-source-parts.py').exists() else transport.parent/'public-source-parts.py'),'verify',str(src),str(dest)],check=True)
 h=J(dest/'EXACT-HANDOFF.json');assert h['packetRange']==co['packetRange'] and h['firstEighthExcluded'] and len(h['cases'])==co['sourceScopes']
 rr=next(iter(h['cases'].values()));assert rr['sha256']==root['sha256'] and rr['orderedInputs']==g['orderedInputs'] and rr['file']==root['file'] and rr['subgoals']==2
 candidate=dest/root['file'];assert sha(candidate)==root['sha256'];cp(candidate,p/root['file']);shutil.rmtree(dest)
for i,(f,h) in enumerate(zip(root['inputs'],root['ordered_proposed_ancestor_sha256'])):
 b=p/f;assert sha(b)==h
 if i:assert ('import OMAReductions.R_'+pathlib.Path(root['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b.read_bytes()
assert len(root['inputs'])==7 and ('import OMAReductions.R_'+pathlib.Path(root['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/root['file']).read_bytes()
assert root['file']=='reductions/'+root['target']+'.R1.lean'
verify_lint(root['file'],p/root['file'])
parents={}
for k in g['globalRootKeys']:
 c=P[k];j=root['ordered_proposed_ancestor_sha256'].index(c['sha256']);assert c['file']==root['inputs'][j] and c['ordered_proposed_ancestor_sha256']==root['ordered_proposed_ancestor_sha256'][:j] and c['inputs']==root['inputs'][:j]
 parents[k]=c
assert next(reversed(parents.values()))['sha256']==g['requiresStrictActualEighthSHA']
(p/'PARENT-CASES.json').write_text(json.dumps(parents,indent=2)+'\n')
(p/'cases.json').write_text(json.dumps({key:root},indent=2)+'\n')
(p/'ROOT-READINESS.json').write_text(json.dumps(g,indent=2)+'\n')
print('R7_DEPTH4_SOURCE_ONLY_PLAN',key,root['sha256'],*parents,flush=True)
