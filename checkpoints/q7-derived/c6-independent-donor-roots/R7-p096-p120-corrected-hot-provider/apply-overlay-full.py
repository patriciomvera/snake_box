import pathlib,json,hashlib,sys,shutil,subprocess,tempfile
p,overlay,oma=map(pathlib.Path,sys.argv[1:4]);label=sys.argv[4];J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
co=J(p/'HOT-COHORT.json');group=f"R7-p{co['packetRange'][0]:03}-{co['packetRange'][1]:03}";assert label==f"{co['packetRange'][0]:03}"
m=overlay/group/'PATCH-MANIFEST.json';D=J(m);assert D['group']==group
C=J(p/'cases.json');by_file={c['file']:k for k,c in C.items()};patches={k:r for k,r in D['cases'].items()if r['file']in by_file}
if not patches:assert len(C)==1 and next(iter(C)).endswith('_shared_depth5');print('NO_TERMINAL_PATCH_FOR_SOLE');sys.exit(0)
with tempfile.TemporaryDirectory()as t:
 out=pathlib.Path(t);subprocess.run([sys.executable,'-I',str(overlay/'emit-exact-overlay.py'),str(m),str(p),str(out),*patches],check=True)
 for r in patches.values():
  k=by_file[r['file']];c=C[k];assert c['subgoals']==0 and c['sha256']==r['oldSHA256'] and c['target']==r['target'] and c['ordered_proposed_ancestor_sha256']==r['ordered_source_ancestor_SHA256'] and r['terminal_only'] and r['inverse_exact']
  src=out/r['file'];dst=p/r['file'];assert H(src)==r['newSHA256'] and H(dst)==r['oldSHA256'];shutil.copyfile(src,dst);c['sha256']=r['newSHA256'];subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(dst)],check=True,stdout=subprocess.DEVNULL)
for k,c in C.items():
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
(p/'cases.json').write_text(json.dumps(C,indent=2)+'\n')
print('R7_EXACT_OVERLAY_APPLIED',group,len(patches),len(C),flush=True)
