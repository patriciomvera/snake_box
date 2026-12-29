import pathlib,json,hashlib,sys,zipfile,tarfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');assert list(C)==[f'r7_p160_{i:02}'for i in range(22,26)] and set(R)=={'r7_p160_shared_depth4','r7_p160_shared_depth5',*[f'r7_p160_{i:02}'for i in range(2,22)]}
seen=set()
def check(k,r,z,sha):
 c=R[k];assert k not in seen and H(z.read_bytes())==sha and r['verdict']=='accepted' and all(c[x]==r[x]for x in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in r['raw'].items():
   ns=[n for n in zz.namelist()if n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 seen.add(k)
key='r7_p160_shared_depth4';c=R[key];d=J('HF-ROOT.json');assert d['job']=='6b33f07462d8b2d468cd4837' and d['sourceRef']=='b4bb2f3fe65e28cc3eadc242e58ccf81a46ecf81' and set(d['results'])=={key}
r=d['results'][key];assert r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
z=p/'HF-ROOT.tar.gz';assert H(z.read_bytes())==d['tarSHA256']
with tarfile.open(z,'r:gz')as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert all(x.isfile()for x in zz.getmembers()) and len(zz.getmembers())==9 and len(r['raw'])==9
 for f,h in r['raw'].items():
  names=[x.name for x in zz.getmembers()if x.name==key+'/'+f or x.name.endswith('/'+key+'/'+f)];assert len(names)==1;b=zz.extractfile(names[0]).read();assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(q)],check=True)
seen.add(key)
key='r7_p160_shared_depth5';d=J('DEPTH5-ROOT.json');assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==52580888067 and d['artifact']==18168899315 and set(d['results'])=={key}
check(key,d['results'][key],p/'DEPTH5-ROOT.zip',d['zipSHA256'])
d=J('ACTUAL-PREFIX.json');assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['overlayRef']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4' and d['run']==52585400181 and d['artifact']==18175382053
assert [k for k,r in d['results'].items()if r['verdict']=='accepted']==[f'r7_p160_{i:02}'for i in range(2,22)] and d['results']['r7_p160_22']['verdict']=='rejected' and d['unbegun']==[f'r7_p160_{i:02}'for i in range(23,26)]
for k,r in d['results'].items():
 if r['verdict']=='accepted':assert r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'};check(k,r,p/'PREFIX.zip',d['zipSHA256'])
assert seen==set(R)
for k,c in C.items():
 assert c['requires']==[] and c['subgoals']==0 and len(c['inputs'])==11
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('P160_FINAL4_STRICT_ACTUAL_PLAN',*C,flush=True)
