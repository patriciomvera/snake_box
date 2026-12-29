import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');co=J('HOT-COHORT.json');assert set(R)=={'r7_p096_shared_depth4','r7_p104_shared_depth5'} and set(R).isdisjoint(C) and len(C)==24 and co['packetRange'] in ([104,107],[108,111])
for key,fn,zname,run,artifact in [('r7_p096_shared_depth4','ACTUAL-DEPTH4.json','provider-18170125065.zip',52576000683,18170125065),('r7_p104_shared_depth5','ACTUAL-DEPTH5.json','provider-18170311375.zip',52579248602,18170311375)]:
 c=R[key];d=J(fn);assert d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==run and d['artifact']==artifact and set(d['results'])=={key};r=d['results'][key]
 assert r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 z=p/zname;assert H(z.read_bytes())==d['zipSHA256']
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in r['raw'].items():
   ns=[n for n in zz.namelist()if n.endswith('/'+key+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(q)],check=True)
 print('STRICT_ACTUAL_SPLIT_PARENT',key,c['sha256'],flush=True)
seen={}
for k,c in C.items():
 assert all(v['sha256'] in c['ordered_proposed_ancestor_sha256']for v in R.values()) and c['sha256'] not in {v['sha256']for v in R.values()}
 assert set(c['requires'])=={x for x,v in seen.items()if v['sha256'] in c['ordered_proposed_ancestor_sha256']}
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen[k]=c
print('R7_SPLIT_ACTUAL_PLAN',len(C),*C,flush=True)
