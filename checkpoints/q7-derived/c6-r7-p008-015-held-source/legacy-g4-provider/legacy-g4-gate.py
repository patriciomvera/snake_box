import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');assert len(R)==1 and len(C)==4 and set(R).isdisjoint(C);k=next(iter(R));c=R[k]
d=J('ACTUAL-ROOT.json');assert d['run']==52576042012 and d['sourceRef']=='333137e0cbabdf9f3a9f46f49c60ac8cb281f139' and d['artifact']=={'r7_next266344_h1_old4':18171892380,'r7_next266344_h2_old4':18170623559,'r7_next313577_h1_old4':18173455211,'r7_next407923_h2_old4':18173610735}[k];r=d['results'][k]
assert r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','ordered_proposed_ancestor_sha256'))
z=p/'ACTUAL-ROOT.zip';assert H(z.read_bytes())==d['zipSHA256']
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r['raw'].items():
  ns=[n for n in zz.namelist()if n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
for j,(key,row) in enumerate(C.items(),1):
 assert row['subgoals']==0 and row['requires']==[] and row['inputs']==c['inputs']+[c['file']] and row['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']]
 assert row['target']==pathlib.Path(c['file']).stem+f'.H{j}'
 for f,h in zip(row['inputs']+[row['file']],row['ordered_proposed_ancestor_sha256']+[row['sha256']]):assert H((p/f).read_bytes())==h
print('R7_LEGACY_H4_ACTUAL_PLAN',k,*C,flush=True)
