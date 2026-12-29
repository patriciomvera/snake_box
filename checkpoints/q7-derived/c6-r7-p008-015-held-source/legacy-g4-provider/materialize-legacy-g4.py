import pathlib,json,hashlib,sys,subprocess,shutil
src,actual,base,p,oma=map(pathlib.Path,sys.argv[1:6]);group=sys.argv[6];J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert group in ('g1','g2','g3','g4')
d=J(actual/'EXACT-ACTUAL.json');assert d['group']==group and d['run']==52576042012 and d['sourceRef']=='333137e0cbabdf9f3a9f46f49c60ac8cb281f139'
rootkey={'g1':'r7_next266344_h1_old4','g2':'r7_next266344_h2_old4','g3':'r7_next313577_h1_old4','g4':'r7_next407923_h2_old4'}[group];root=d['results'][rootkey];assert root['verdict']=='accepted' and root['subgoals']==4 and root['sha256']=={'g1':'c0e097d6dab381d331076ef4e9dbbda750b4caaa98756c49dfdc898fad5f86fc','g2':'bdabbabd140788ca3f878b82d46a8207cbd4cde84ebc30a4ef53c8225162b202','g3':'51db36668c0e19a00c265111964674cf1bb904426e2e3fdeb1f26aacf69fcf5b','g4':'ea0b9267f250c980510dcf45a258b82f353333c62bdaebab38dbcb76a0a90187'}[group]
C=J(src/'cases.json');assert len(C)==16
C={k:v for k,v in C.items()if k.startswith(rootkey+'_small')};assert list(C)==[rootkey+'_small'+str(i)for i in range(1,5)]
root['inputs']=next(iter(C.values()))['inputs'][:-1]
assert len(root['inputs'])==len(root['ordered_proposed_ancestor_sha256'])==13
p.mkdir()
for f in ('validate.py','check-leaves.sh','pins.py','fetch-inputs.py','oma-main.txt','oma-objects.txt'):shutil.copyfile(base/f,p/f)
def cp(f,h):
 z=src/f;assert H(z)==h
 dst=p/f;dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert H(dst)==h
 else:shutil.copyfile(z,dst)
for j,(k,c) in enumerate(C.items(),1):
 assert c['subgoals']==0 and c['inputs']==root['inputs']+[root['file']] and c['ordered_proposed_ancestor_sha256']==root['ordered_proposed_ancestor_sha256']+[root['sha256']]
 assert c['target']==pathlib.Path(root['file']).stem+f'.H{j}' and c['file']=='proofs/'+c['target']+'.lean'
 b=(src/c['file']).read_text();assert 'c6ExternalInputIndex' not in b and 'oldRoute' in b and 'oldPg' in b and 'newRoute' not in b and 'exact h _ rr.1' in b
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):cp(f,h)
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/c['file'])],check=True,stdout=subprocess.DEVNULL)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True).splitlines()
 assert c['file']in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 c['requires']=[]
root={k:root[k]for k in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256')}
(p/'EXTERNAL-CASES.json').write_text(json.dumps({rootkey:root},indent=2)+'\n');(p/'cases.json').write_text(json.dumps(C,indent=2)+'\n')
shutil.copyfile(actual/'EXACT-ACTUAL.json',p/'ACTUAL-ROOT.json');z=actual/f'raw-{d["artifact"]}.zip';assert H(z)==d['zipSHA256'];shutil.copyfile(z,p/'ACTUAL-ROOT.zip')
print('R7_LEGACY_SOURCE_ONLY',group,rootkey,*C,flush=True)
