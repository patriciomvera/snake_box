import json,pathlib,sys,hashlib,subprocess
p,oma=map(pathlib.Path,sys.argv[1:3]);J=lambda f:json.loads((p/f).read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
C=J('cases.json');R=J('EXTERNAL-CASES.json');assert list(C)==[f'r7_p032_{i}'for i in range(37,41)] and len(R)==38
k='r7_p032_40';c=C[k];assert c['sha256']=='c3e6282176edc8084b961384e38dc64f1de5931c341491af36bb2254f4c57c26';V=J('ACTUAL-V3.json');F=J('WHOLE40-SOLE40-FRONTIER.json')
assert H(p/'ACTUAL-V3.json')=='43b5ad43a2ee9f03b9d11b812e8b66f655b053667e28c2a78996bcc792641925' and H(p/'WHOLE40-SOLE40-FRONTIER.json')=='865d89103f95a783179e0118da028354f7272305fff8e8ea6c21326a509a9c34'
assert F['missing']==[k] and F['missingSourceSHA']==c['sha256'] and F['missingOrdered']==c['ordered_proposed_ancestor_sha256'] and F['missingTarget']==c['target']
for j,r in C.items():
 assert all(V['results'][j][a]==v for a,v in r.items())
 if j!=k:assert V['results'][j]['verdict']=='accepted';R[j]=r
assert len(R)==41 and k not in R
for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file'] in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
(p/'cases.json').write_text(json.dumps({k:c},indent=2)+'\n');(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
print('P032_SOLE40_SOURCE_PASS',k,c['sha256'],len(R))
