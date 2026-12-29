import hashlib,json,pathlib,shutil,subprocess,sys
s,base,p,oma=map(pathlib.Path,sys.argv[1:5]); mode=sys.argv[5]
assert mode in ('source','actual')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
J=lambda f:json.loads(f.read_bytes())
assert sha(s/'EXACT-HANDOFF.json')=='912f1329e4eeec531f2392049cb1d6e32df93f78d4a99a64f60330dbb7795c38'
d=J(s/'EXACT-HANDOFF.json'); assert d['packetRange']==[40,47] and d['firstEighthExcluded'] and len(d['cases'])==41
assert sha(s/'SOURCE-AUDIT.json')==d['sourceAuditSHA'] and sha(s/'STATIC-LINT.json')==d['staticLintSHA']
assert subprocess.check_output(['git','-C',str(oma),'rev-parse','HEAD'],text=True).strip()=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
def cp(a,b):
 b.parent.mkdir(parents=True,exist_ok=True)
 if b.exists():assert a.read_bytes()==b.read_bytes(),str(b)
 else:shutil.copyfile(a,b)
p.mkdir()
for f in base.rglob('*'):
 if f.is_file() and not f.is_symlink():cp(f,p/f.relative_to(base))
subprocess.run([sys.executable,'-I',str(p/'independent-gate.py'),str(p),'r7_independent_04'],check=True)
shutil.copyfile(p/'cases.json',p/'IMMEDIATE-CASES.json')
C={}; seen={}; rootk='r7_p032_shared_depth4'
for j,(id,r) in enumerate(d['cases'].items()):
 k=rootk if j==0 else f'r7_p040_{j:02}'
 assert id==pathlib.Path(r['file']).stem
 f=r['file']; b=s/f
 assert sha(b)==r['sha256'] and b.stat().st_size==r['bytes'] and r['sha256'] not in seen and r['status']=='SOURCE_ONLY_NOT_ACCEPTED'
 cp(b,p/f)
 fs=[]; hs=[]; rs=[]
 for a in r['orderedInputs']:
  ff=a['path']; h=a['sha256']; ref=a['ref']; z=(s if ref=='THIS_SOURCE_COHORT' else base)/ff
  assert ref in ('THIS_SOURCE_COHORT','a2423ec614a91edb79967508cde6e8451dbc5b71') and sha(z)==h
  if ref=='THIS_SOURCE_COHORT':assert h in seen;rs.append(seen[h])
  if fs:assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in z.read_bytes()
  fs.append(ff);hs.append(h);cp(z,p/ff)
 assert hs[6].startswith('140212ae') and ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in b.read_bytes()
 assert f==('reductions/'+r['target']+'.R1.lean' if r['subgoals'] else 'proofs/'+r['target']+'.lean')
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(b)],check=True,stdout=subprocess.DEVNULL)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',f],cwd=oma,text=True).splitlines()
 assert f in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 C[k]={x:r[x] for x in ('target','file','sha256','subgoals')};C[k].update(inputs=fs,ordered_proposed_ancestor_sha256=hs,requires=rs)
 seen[r['sha256']]=k
root=C[rootk]; assert root['sha256'].startswith('11bb5fca') and root['subgoals']==2 and len(root['inputs'])==7 and not root['requires']
assert set(root['ordered_proposed_ancestor_sha256'][:6])==set(J(p/'IMMEDIATE-CASES.json')['r7_independent_04']['ordered_proposed_ancestor_sha256'])
(p/'ALL-CASES.json').write_text(json.dumps(C,indent=2)+'\n')
(p/'cases.json').write_text(json.dumps({rootk:root},indent=2)+'\n')
print('SOURCE_EXACT41_LINT_NO_CONFLICT',rootk,root['sha256'],flush=True)
