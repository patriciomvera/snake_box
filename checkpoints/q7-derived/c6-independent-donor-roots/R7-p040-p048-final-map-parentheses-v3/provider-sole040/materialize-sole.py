import json,pathlib,sys,hashlib,subprocess
p,oma=map(pathlib.Path,sys.argv[1:3]);J=lambda f:json.loads((p/f).read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
C=J('cases.json');R=J('EXTERNAL-CASES.json');assert list(C)==[f'r7_p040_{i}'for i in range(37,41)] and len(R)==38
k='r7_p040_40';c=C[k];assert c['sha256']=='d6b9e23739cfc80c6e9275b2d138a7d78e3296327f42a718f70fc1e1e26c76d3';V=J('ACTUAL-V3.json');F=J('WHOLE40-SOLE40-FRONTIER.json')
assert H(p/'ACTUAL-V3.json')=='dd38c6b5ac6b7a2ab004aeda9b457d1f9e6fb369b165138b97c3b67bf8e3c785' and H(p/'WHOLE40-SOLE40-FRONTIER.json')=='177d2eb53f78fdc15251dbb2c99ff2257fb4010676257a405db7de5c2ee3bd01'
assert F['missing']==[k] and F['missingSourceSHA']==c['sha256'] and F['missingOrdered']==c['ordered_proposed_ancestor_sha256'] and F['missingTarget']==c['target']
for j,r in C.items():
 assert all(V['results'][j][a]==v for a,v in r.items())
 if j!=k:assert V['results'][j]['verdict']=='accepted';R[j]=r
assert len(R)==41 and k not in R
for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file'] in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
(p/'cases.json').write_text(json.dumps({k:c},indent=2)+'\n');(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
print('P040_SOLE40_SOURCE_PASS',k,c['sha256'],len(R))
