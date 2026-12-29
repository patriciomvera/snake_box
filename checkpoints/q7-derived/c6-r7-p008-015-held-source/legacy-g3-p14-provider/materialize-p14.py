import pathlib,json,hashlib,sys,subprocess,shutil
src,audit,base,p,oma=map(pathlib.Path,sys.argv[1:6]);J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
A=J(audit);rr=[r for r in A['actualRows']if r['sourceSHA']=='42e444afcc12a08e14a051ea98350dd6e2542738ff3ff70a5d0d4ed31eab7942'];assert len(rr)==1;r=rr[0];assert r['sourceRef']=='33ac07250d65e0ad57e1fefba30dc7378605cf48' and r['key']=='r7_next407923_h1_old4' and r['job']=='52504926639/162435992702' and r['guard']
C=J(src/'cases.json');key='r7_next407923_h1_small4_split';assert list(C)==[key]+[key+'_h'+str(i)for i in range(1,5)]
c=C[key];assert c['sha256']=='8078ccc02ee7868dc10f82356af25fb556a8e2064faf3a8208e9571891f8b2b7' and c['subgoals']==4 and c['ordered_proposed_ancestor_sha256']==r['orderedAncestorSHAs']+[r['sourceSHA']]
rootfile=c['inputs'][-1];assert pathlib.Path(rootfile).stem+'.H4'==c['target'] and c['target'] in r['children']
root=dict(target=r['target'],file=rootfile,sha256=r['sourceSHA'],subgoals=4,inputs=c['inputs'][:-1],ordered_proposed_ancestor_sha256=r['orderedAncestorSHAs'])
p.mkdir()
for f in ('validate.py','check-leaves.sh','pins.py','fetch-inputs.py','oma-main.txt','oma-objects.txt'):shutil.copyfile(base/f,p/f)
def cp(f,h):
 z=src/f;assert H(z)==h;dst=p/f;dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert H(dst)==h
 else:shutil.copyfile(z,dst)
for k,q in C.items():
 assert q['sha256']!='e7a71d025f0718270ff5b993a936675a9ceebbb71ed1568bd4b0c564fb884696'
 if k!=key:
  assert q['subgoals']==0 and q['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']]
  text=(src/q['file']).read_text();assert 'oldRoute' in text and 'oldPg' in text and 'c6ExternalInputIndex' not in text and 'newRoute' not in text
 else:
  text=(src/q['file']).read_text();assert 'by_cases q0 : i < 11584' in text and 'by_cases q1 : i < 11776' in text and 'by_cases q2 : i < 11968' in text
 for f,h in zip(q['inputs']+[q['file']],q['ordered_proposed_ancestor_sha256']+[q['sha256']]):cp(f,h)
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(p/q['file'])],check=True,stdout=subprocess.DEVNULL)
 look=subprocess.check_output([sys.executable,'-I','tools/lint.py','--base-paths',q['file']],cwd=oma,text=True).splitlines()
 assert q['file'] in look and not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look],cwd=oma,text=True).strip()
 q['requires']=[] if k==key else [key]
(p/'EXTERNAL-CASES.json').write_text(json.dumps({r['key']:root},indent=2)+'\n');(p/'cases.json').write_text(json.dumps({key:c},indent=2)+'\n');(p/'HELD-CHILDREN.json').write_text(json.dumps({k:v for k,v in C.items()if k!=key},indent=2)+'\n');(p/'EXPECTED-RAW-PARENT.json').write_text(json.dumps(r,indent=2)+'\n')
print('R7_P14_SOURCE_ONLY_SOLE',key,'4 smaller terminal children held',flush=True)
