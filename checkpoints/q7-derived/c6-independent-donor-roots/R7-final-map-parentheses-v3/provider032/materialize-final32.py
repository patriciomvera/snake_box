import pathlib,json,hashlib,sys,shutil,subprocess,tempfile
src,base,overlay,v3,p,oma=map(pathlib.Path,sys.argv[1:7]);label=sys.argv[7];assert label=='032'
J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
S=J(src/'EXACT-HANDOFF.json');assert len(S['cases'])==41 and S['packetRange']==[int(label),int(label)+7]
p.mkdir();shutil.copytree(base,p,dirs_exist_ok=True)
subprocess.run([sys.executable,'-I',str(p/'independent-gate.py'),str(p),'r7_independent_04'],check=True)
R={'r7_independent_04':J(p/'cases.json')['r7_independent_04']};C={};seen={}
def cp(a,b):
 b.parent.mkdir(exist_ok=True,parents=True)
 if b.exists():assert a.read_bytes()==b.read_bytes()
 else:shutil.copyfile(a,b)
for j,(case,r) in enumerate(S['cases'].items()):
 key='r7_p032_shared_depth4'if j==0 else f'r7_p{label}_{j:02}'
 f=r['file'];assert H(src/f)==r['sha256'] and (src/f).stat().st_size==r['bytes'];cp(src/f,p/f)
 fs=[];hs=[]
 for a in r['orderedInputs']:
  ff=a['path'];h=a['sha256'];z=(src if a['ref']=='THIS_SOURCE_COHORT' else base)/ff;assert H(z)==h
  if fs:assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in z.read_bytes()
  fs.append(ff);hs.append(h);cp(z,p/ff)
 assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
 C[key]={x:r[x]for x in ('target','file','sha256','subgoals')};C[key].update(inputs=fs,ordered_proposed_ancestor_sha256=hs,requires=[])
 if j<=36:R[key]=C[key]
# exact four earlier v2 accepted terminal overlays, no source changes beyond prior accepted bytes
group=f'R7-p{label}-{int(label)+7:03}';m=overlay/group/'PATCH-MANIFEST.json';D=J(m);assert D['group']==group
byfile={v['file']:k for k,v in R.items()};patch=D['cases'];assert len(patch)==4
with tempfile.TemporaryDirectory()as t:
 out=pathlib.Path(t);subprocess.run([sys.executable,'-I',str(overlay/'emit-exact-overlay.py'),str(m),str(p),str(out),*patch],check=True)
 for r in patch.values():
  k=byfile[r['file']];c=R[k];assert k in [f'r7_p{label}_{i:02}'for i in range(3,7)] and c['sha256']==r['oldSHA256'] and c['ordered_proposed_ancestor_sha256']==r['ordered_source_ancestor_SHA256']
  z=out/r['file'];assert H(z)==r['newSHA256'];shutil.copyfile(z,p/r['file']);c['sha256']=r['newSHA256']
# final map v3 exact corrected four, target/order independent; no prior key remains in execution set
M=J(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json');assert H(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json').startswith('1357b1f6')
N={}
for j in range(37,41):
 k=f'r7_p{label}_{j:02}';c=C[k];r=M['records'][c['target']];old=r['original'];assert all(c[f]==old[f]for f in ('target','file','sha256','subgoals')) and c['inputs']==[a['path']for a in old['orderedInputs']] and c['ordered_proposed_ancestor_sha256']==[a['sha256']for a in old['orderedInputs']]
 with tempfile.TemporaryDirectory() as t:
  z=pathlib.Path(t)/'corrected.lean';subprocess.run([sys.executable,'-I',str(v3/'emit-final-map-overlay.py'),str(p/c['file']),str(z),c['sha256'],r['newSha256']],check=True);shutil.copyfile(z,p/c['file'])
 c['sha256']=r['newSha256'];subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file']in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 N[k]=c
assert len(R)==38 and len(N)==4 and set(R).isdisjoint(N)
for k,c in {**R,**N}.items():
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n');(p/'cases.json').write_text(json.dumps(N,indent=2)+'\n')
print('R7_FINAL4_SOURCE_ONLY',label,'strict external expected',len(R),*N,flush=True)
