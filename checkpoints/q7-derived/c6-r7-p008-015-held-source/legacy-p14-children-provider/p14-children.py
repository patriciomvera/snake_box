import pathlib,json,hashlib,sys,subprocess,shutil
p,actual,oma=map(pathlib.Path,sys.argv[1:4]);J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
# old physical parent and source split already verified by exact p14-gate.py; this transforms the prepared source-only package.
subprocess.run([sys.executable,'-I',str(p/'hot-gate.py'),str(p)],check=True)
R=J(p/'EXTERNAL-CASES.json');C=J(p/'cases.json');N=J(p/'HELD-CHILDREN.json');key='r7_next407923_h1_small4_split';assert set(C)=={key} and set(N)=={key+'_h'+str(i)for i in range(1,5)}
c=C[key];assert c['sha256']=='8078ccc02ee7868dc10f82356af25fb556a8e2064faf3a8208e9571891f8b2b7'
for k,v in N.items():
 assert v['requires']==[key] and v['subgoals']==0 and v['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']] and v['inputs']==c['inputs']+[c['file']]
 for f,h in zip(v['inputs']+[v['file']],v['ordered_proposed_ancestor_sha256']+[v['sha256']]):assert H(p/f)==h
 b=(p/v['file']).read_text();assert 'oldRoute' in b and 'oldPg' in b and 'c6ExternalInputIndex' not in b and 'newRoute' not in b
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/v['file'])],check=True)
 v['requires']=[]
R[key]=c
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n');(p/'cases.json').write_text(json.dumps(N,indent=2)+'\n')
for f,n in [('EXACT-ACTUAL.json','ACTUAL-SPLIT.json'),('raw-18174685188.zip','ACTUAL-SPLIT.zip')]:shutil.copyfile(actual/f,p/n)
print('P14_FINAL4_SOURCE_ONLY_PASS',*N)
