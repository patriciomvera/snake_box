import json,pathlib,sys,hashlib,shutil,subprocess
p,patch,oma=map(pathlib.Path,sys.argv[1:4]);J=lambda p:json.loads(p.read_bytes());H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert H(patch/'PATCH-MANIFEST.json')=='d7b114987de4116898c1b1752cb3c5f7ee0b83a94eb3aaa0a5f7ebb54e930346'
m=J(patch/'PATCH-MANIFEST.json');C=J(p/'cases.json');R=J(p/'ROOT-CASE.json');assert len(C)==40 and len(R)==1 and list(m['cases'])==[f'r7_p032_{i:02}'for i in range(3,7)]
accepted=m['prior_accepted_untouched'];assert accepted==['r7_p032_01','r7_p032_02'];R.update({k:C.pop(k)for k in accepted})
for k,r in m['cases'].items():
 c=C[k];assert c['subgoals']==r['subgoals']==0 and c['sha256']==r['old_sha256'] and all(c[a]==r[a]for a in ('target','file','inputs','ordered_proposed_ancestor_sha256','requires'))
 assert r['static_lint']['ok'] and r['target_unchanged'] and r['ordered_ancestry_unchanged']
 src=patch/r['file'];dst=p/c['file'];assert H(src)==r['sha256'] and H(dst)==r['old_sha256'] and src.stat().st_size==r['bytes']
 shutil.copyfile(src,dst);c['sha256']=r['sha256'];subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(dst)],check=True,stdout=subprocess.DEVNULL)
for k,c in C.items():
 c['requires']=[a for a in c['requires'] if a not in accepted]
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
assert len(C)==38 and set(C).isdisjoint(R)
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
(p/'cases.json').write_text(json.dumps(C,indent=2)+'\n')
print('R7_RESIDUAL_SOURCE_READY',len(C),'retained',*R,flush=True)
