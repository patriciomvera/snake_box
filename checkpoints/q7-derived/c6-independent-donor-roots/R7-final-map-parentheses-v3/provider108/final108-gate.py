import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');assert list(C)==[f'r7_p108_{i:02}'for i in range(22,26)] and set(R)=={'r7_p096_shared_depth4','r7_p104_shared_depth5',*[f'r7_p108_{i:02}'for i in range(2,22)]}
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
for key,fn,run,aid in [('r7_p096_shared_depth4','ACTUAL-DEPTH4.json',52576000683,18170125065),('r7_p104_shared_depth5','ACTUAL-DEPTH5.json',52579248602,18170311375)]:
 d=J(fn);assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==run and d['artifact']==aid and set(d['results'])=={key}
 check(key,d['results'][key],p/f'provider-{aid}.zip',d['zipSHA256'])
d=J('ACTUAL-PREFIX.json');assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['overlayRef']=='8225dafeac3d14f0b103906cd3f4eb74c93ef9e4' and d['run']==52581941067 and d['artifact']==18173783924
assert [k for k,r in d['results'].items()if r['verdict']=='accepted']==[f'r7_p108_{i:02}'for i in range(2,22)] and d['results']['r7_p108_22']['verdict']=='rejected' and d['unbegun']==[f'r7_p108_{i:02}'for i in range(23,26)]
for k,r in d['results'].items():
 if r['verdict']=='accepted':assert r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'};check(k,r,p/'PREFIX.zip',d['zipSHA256'])
assert seen==set(R)
for k,c in C.items():
 assert c['requires']==[] and c['subgoals']==0 and len(c['inputs'])==11
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
print('P108_FINAL4_STRICT_ACTUAL_PLAN',*C,flush=True)
