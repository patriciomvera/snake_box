import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');assert set(R)=={'r7_p032_shared_depth4','r7_p032_01','r7_p032_02'} and list(C)==[f'r7_p032_{i:02}'for i in range(3,41)]
for fname,zname,run,job in [('ACTUAL-DEPTH4.json','provider-18164329990.zip',52572155523,162666791526),('ACTUAL-PREFIX.json','provider-18169070248.zip',52574395207,162674597503)]:
 d=J(fname);assert d['sourceRef']=='4809dca0c2c8b9e71d8eb52bdcac2df27b595edc' and d['actualAccepted']==len(d['rows'])
 for r in d['rows']:
  k=r['key'];c=R[k];assert r['run']==run and r['job']==job and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==c['subgoals'] and r['orderedAncestors']==[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
  z=p/zname;assert H(z.read_bytes())==r['zipSHA']
  with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
   q=pathlib.Path(t);assert zz.testzip()is None
   for f,h in r['rawSHA'].items():
    ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
   subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
  print('STRICT_ACTUAL_PREFIX',k,c['sha256'],flush=True)
seen=set()
for k,c in C.items():
 assert set(c['requires'])<=seen and not set(c['requires'])&set(R)
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen.add(k)
print('R7_RESIDUAL_ACTUAL_PLAN',len(C),*C,flush=True)
