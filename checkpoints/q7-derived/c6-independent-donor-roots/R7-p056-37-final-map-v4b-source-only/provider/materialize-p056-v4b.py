import pathlib,json,hashlib,subprocess,sys,shutil
p,v4,oma=map(pathlib.Path,sys.argv[1:4]);J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
k='r7_p056_37';C=J(p/'cases.json');R=J(p/'EXTERNAL-CASES.json')
assert list(C)==[f'r7_p056_{i:02}'for i in range(37,41)] and len(R)==38
# Independently validate the previous exact v3 physical parent/raw package before replacing only the rejected source.
subprocess.run([sys.executable,'-I',str(p/'hot-gate.py'),str(p)],check=True)
c=C[k];old='b006a2a091ea520ad259c9214cdc34a40426d598c8ecdad33d8fae07f25a2833';new='d358f72fdf3b7ccf9973df294d75b1f06f43d83fa7bcf5780648802e2513e093';assert c['sha256']==old and H(p/c['file'])==old
A=J(v4/'EXACT-V4B-AUDIT.json');S=J(v4/'SOURCE-RECORD.json');assert A['prior_v3_failed_source']==old and A['candidate_sha256']==new and A['candidate_bytes']==498104 and A['row_count']==4992 and A['same_exact_import_and_target'] and A['static_lint']=='PASS' and A['actual_official']=='NOT_RUN'
assert S['newSha256']==old and S['original']['file']==c['file'] and S['original']['target']==c['target'] and c['subgoals']==0 and not c['requires']
assert c['inputs']==[a['path']for a in A['orderedInputs']] and c['ordered_proposed_ancestor_sha256']==[a['sha256']for a in A['orderedInputs']] and A['orderedInputs']==S['original']['orderedInputs']
src=v4/'p056_37-v4b.lean';assert H(src)==new and src.stat().st_size==498104
oldtext=(p/c['file']).read_text();newtext=src.read_text()
assert oldtext.splitlines()[0]==newtext.splitlines()[0]
def declaration(t):return next(l for l in t.splitlines()if l.startswith('theorem OMA.solution :'))
assert declaration(oldtext)==declaration(newtext)
for key,row in C.items():
 if key!=k:(p/row['file']).unlink()
shutil.copyfile(src,p/c['file']);c['sha256']=new
for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True)
look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines();assert c['file']in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
(p/'cases.json').write_text(json.dumps({k:c},indent=2)+'\n')
# Source-only independent QA fixture; no credit until direct pinned core Lean compiles.
q=p/'router-qa';q.mkdir();shutil.copyfile(v4/'core-route-qa.lean',q/'positive.lean')
(q/'negative.lean').write_text('import Lean\nexample (p : Nat) (hp : p ∈ [68]) : p < 68 := by\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n  subst p\n  decide +kernel\n')
shutil.copyfile(v4/'EXACT-V4B-AUDIT.json',p/'EXACT-V4B-AUDIT.json')
print('R7_P056_V4B_SOLE_SOURCE_PASS',k,new,flush=True)
