import pathlib,json,hashlib,sys,subprocess,shutil,tempfile
p,actual,v3,oma=map(pathlib.Path,sys.argv[1:5]);J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
# Original exact source + v2 overlay physical gate, before modifying ONLY final four source files.
subprocess.run([sys.executable,'-I',str(p/'hot-gate.py'),str(p)],check=True)
R=J(p/'EXTERNAL-CASES.json');C=J(p/'cases.json');assert set(R)=={'r7_p096_shared_depth4','r7_p104_shared_depth5'} and list(C)==[f'r7_p104_{i:02}'for i in range(2,26)]
M=J(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json');assert H(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json')=='1357b1f6aa61ba8c6974a6fe942ca6cabc13cd7dfdb9612c3845ce50094fa8d9'
N={}
for k,c in C.items():
 i=int(k[-2:]);c['requires']=[]
 if i<=21:R[k]=c;continue
 r=M['records'][c['target']];old=r['original'];assert all(c[f]==old[f]for f in ('target','file','sha256','subgoals')) and c['inputs']==[a['path']for a in old['orderedInputs']] and c['ordered_proposed_ancestor_sha256']==[a['sha256']for a in old['orderedInputs']]
 with tempfile.TemporaryDirectory()as t:
  z=pathlib.Path(t)/'new.lean';subprocess.run([sys.executable,'-I',str(v3/'emit-final-map-overlay.py'),str(p/c['file']),str(z),c['sha256'],r['newSha256']],check=True);shutil.copyfile(z,p/c['file'])
 c['sha256']=r['newSha256'];subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file']in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 N[k]=c
assert len(R)==22 and len(N)==4 and set(R).isdisjoint(N)
for c in {**R,**N}.values():
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n');(p/'cases.json').write_text(json.dumps(N,indent=2)+'\n')
shutil.copyfile(actual/'EXACT-ACTUAL-PREFIX.json',p/'ACTUAL-PREFIX.json');shutil.copyfile(actual/'raw-18174042011.zip',p/'PREFIX.zip')
print('P104_FINAL4_SOURCE_PASS',*N)
