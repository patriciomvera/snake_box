import pathlib,json,hashlib,sys,shutil,subprocess,tempfile
p,overlay,oma=map(pathlib.Path,sys.argv[1:4]);label=sys.argv[4];group={'040':'R7-p040-047','048':'R7-p048-055','056':'R7-p056-063'}[label]
J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
m=overlay/group/'PATCH-MANIFEST.json';D=J(m);assert D['group']==group
C=J(p/'cases.json');R=J(p/'ROOT-CASE.json');prefix=J(p/'ACTUAL-PREFIX.json')
accepted=[f'r7_p{label}_01',f'r7_p{label}_02'];assert [k for k,v in prefix.get('accepted',prefix.get('results')).items()if v['verdict']=='accepted']==accepted and len(C)==40
for k in accepted:
 c=C.pop(k);a=prefix.get('accepted',prefix.get('results'))[k];assert all(c[x]==a[x]for x in ('target','file','sha256','inputs','ordered_proposed_ancestor_sha256','subgoals'));R[k]=c
patches=D['cases'];by_file={c['file']:k for k,c in C.items()};assert len(patches)==4
with tempfile.TemporaryDirectory() as t:
 out=pathlib.Path(t)
 subprocess.run([sys.executable,'-I',str(overlay/'emit-exact-overlay.py'),str(m),str(p),str(out),*patches],check=True)
 for r in patches.values():
  k=by_file[r['file']];c=C[k];assert k in [f'r7_p{label}_{i:02}'for i in range(3,7)] and c['subgoals']==0 and c['sha256']==r['oldSHA256'] and c['target']==r['target'] and c['ordered_proposed_ancestor_sha256']==r['ordered_source_ancestor_SHA256'] and r['terminal_only'] and r['inverse_exact']
  src=out/r['file'];dst=p/r['file'];assert H(src)==r['newSHA256'] and H(dst)==r['oldSHA256']
  shutil.copyfile(src,dst);c['sha256']=r['newSHA256'];subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(dst)],check=True,stdout=subprocess.DEVNULL)
for k,c in C.items():
 c['requires']=[a for a in c['requires']if a not in accepted]
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
assert len(C)==38 and set(C).isdisjoint(R)
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n')
(p/'cases.json').write_text(json.dumps(C,indent=2)+'\n')
print('R7_OVERLAY_RESIDUAL_SOURCE_READY',label,len(C),'retained',*R,flush=True)
