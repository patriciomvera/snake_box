import pathlib,json,hashlib,sys,tarfile,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');co=J('HOT-COHORT.json');assert set(R).isdisjoint(C) and len(R)in(1,2) and len(C) in (1,co['sourceScopes']-len(R))
ids={'128':'6b33f06a62d8b2d468cd482f','144':'6b33f06062d8b2d468cd482d','160':'6b33f07462d8b2d468cd4837','176':'6b33f07dd7c8c7969f50cc37','192':'6b33f090d7c8c7969f50cc6d','208':'6b33f09962d8b2d468cd485b','224':'6b33f0a262d8b2d468cd4863','240':'6b33f08762d8b2d468cd484d'}
k=next(iter(R));assert k.endswith('_shared_depth4');label=k.split('_')[1][1:];c=R[k]
d=J('HF-ROOT.json');assert d['job']==ids[label] and d['sourceRef']=='b4bb2f3fe65e28cc3eadc242e58ccf81a46ecf81' and set(d['results'])=={k};r=d['results'][k]
assert r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
z=p/'HF-ROOT.tar.gz';assert H(z.read_bytes())==d['tarSHA256']
with tarfile.open(z,'r:gz')as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert all(x.isfile()for x in zz.getmembers()) and len(zz.getmembers())==9 and len(r['raw'])==9
 for f,h in r['raw'].items():
  names=[x.name for x in zz.getmembers()if x.name==k+'/'+f or x.name.endswith('/'+k+'/'+f)];assert len(names)==1;b=zz.extractfile(names[0]).read();assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
print('STRICT_HF_PARENT',k,c['sha256'],ids[label],flush=True)
# optional one-time shared depth5 must have its own independent exact Git receipt. No synthetic ancestry.
if len(R)==2:
 k2=next(iter(list(R)[1:]));c2=R[k2];assert k2 in ('r7_p160_shared_depth5','r7_p232_shared_depth5')
 d2=J('DEPTH5-ROOT.json');assert d2['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d2['run']==52580888067 and d2['artifact']=={'r7_p160_shared_depth5':18168899315,'r7_p232_shared_depth5':18171795326}[k2] and set(d2['results'])=={k2};r2=d2['results'][k2];assert r2['verdict']=='accepted' and all(c2[f]==r2[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 z2=p/'DEPTH5-ROOT.zip';assert H(z2.read_bytes())==d2['zipSHA256']
 with zipfile.ZipFile(z2)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in r2['raw'].items():
   names=[x for x in zz.namelist()if x.endswith('/'+k2+'/'+f)];assert len(names)==1;b=zz.read(names[0]);assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k2,str(q)],check=True)
 print('STRICT_DEPTH5_PARENT',k2,c2['sha256'],flush=True)
seen={}
for key,row in C.items():
 assert all(v['sha256'] in row['ordered_proposed_ancestor_sha256'] for v in R.values()) and row['sha256'] not in {v['sha256']for v in R.values()}
 assert set(row['requires'])=={x for x,v in seen.items()if v['sha256'] in row['ordered_proposed_ancestor_sha256']}
 for f,h in zip(row['inputs']+[row['file']],row['ordered_proposed_ancestor_sha256']+[row['sha256']]):assert H((p/f).read_bytes())==h
 seen[key]=row
print('R7_HF_CORRECTED_HOT_ACTUAL_PLAN',len(C),*C,flush=True)
