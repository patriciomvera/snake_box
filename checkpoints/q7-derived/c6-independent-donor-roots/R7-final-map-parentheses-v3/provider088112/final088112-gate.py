import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');label=next(iter(C)).split('_')[1][1:];assert label in ('088','112') and list(C)==[f'r7_p{label}_{i:02}'for i in range(37,41)]
rk={'088':'r7_p080_shared_depth4','112':'r7_p112_shared_depth4'}[label];assert set(R)=={rk,*[f'r7_p{label}_{i:02}'for i in range(1,37)]}
seen=set()
def check(k,r,z,sha):
 c=R[k]; assert k not in seen and H(z.read_bytes())==sha and r['verdict']=='accepted' and (k==rk or (r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'}))
 assert all(c[x]==r[x]for x in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 with zipfile.ZipFile(z) as zz,tempfile.TemporaryDirectory() as t:
  q=pathlib.Path(t);assert zz.testzip() is None
  for f,h in r['raw'].items():
   ns=[n for n in zz.namelist()if n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 seen.add(k)
d=J('ACTUAL-DEPTH4.json');assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==52576000683 and d['artifact']=={'088':18168338780,'112':18167288468}[label] and set(d['results'])=={rk}
check(rk,d['results'][rk],p/'DEPTH4.zip',d['zipSHA256'])
d=J('ACTUAL-PREFIX.json');assert d['run']=={'088':52579386428,'112':52579248602}[label] and d['artifact']=={'088':18174756697,'112':18175850801}[label] and d['overlayRef']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4'
assert [k for k,r in d['results'].items()if r['verdict']=='accepted']==[f'r7_p{label}_{i:02}'for i in range(1,37)] and d['results'][f'r7_p{label}_37']['verdict']=='rejected' and d['unbegun']==[f'r7_p{label}_{i:02}'for i in range(38,41)]
for k,r in d['results'].items():
 if r['verdict']=='accepted':check(k,r,p/'PREFIX.zip',d['zipSHA256'])
assert seen==set(R)
for k,c in C.items():
 assert c['subgoals']==0 and c['requires']==[] and len(c['inputs'])==10 and R[rk]['sha256'] in c['ordered_proposed_ancestor_sha256']
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('R7_FINAL4_STRICT_ACTUAL_PLAN',label,len(C),'strict prior',len(R),*C)
