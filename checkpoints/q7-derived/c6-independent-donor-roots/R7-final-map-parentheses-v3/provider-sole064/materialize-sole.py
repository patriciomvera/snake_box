import json,pathlib,sys,hashlib,subprocess
p,oma=map(pathlib.Path,sys.argv[1:3]);J=lambda f:json.loads((p/f).read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
C=J('cases.json');R=J('EXTERNAL-CASES.json');assert list(C)==[f'r7_p064_{i}'for i in range(37,41)] and len(R)==37
k='r7_p064_40';c=C[k];assert c['sha256']=='fdfca3151594647331f65baccc301dff25209fc85c82ad03169b0f271c27b16c';V=J('ACTUAL-V3.json');F=J('WHOLE40-SOLE40-FRONTIER.json')
assert H(p/'ACTUAL-V3.json')=='c87d2144c216a6def47304ecf790d13fc07034cb1c2220309c97094d466e7995' and H(p/'WHOLE40-SOLE40-FRONTIER.json')=='1b3cce03bfaf37f2bd9a1581b52a1d1c521ec6e876c7c787d6ad8a445461f1e9'
assert F['missing']==[k] and F['missingSourceSHA']==c['sha256'] and F['missingOrdered']==c['ordered_proposed_ancestor_sha256'] and F['missingTarget']==c['target']
for j,r in C.items():
 assert all(V['results'][j][a]==v for a,v in r.items())
 if j!=k:assert V['results'][j]['verdict']=='accepted';R[j]=r
assert len(R)==40 and k not in R
for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file'] in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
(p/'cases.json').write_text(json.dumps({k:c},indent=2)+'\n');(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
print('P064_SOLE40_SOURCE_PASS',k,c['sha256'],len(R))
