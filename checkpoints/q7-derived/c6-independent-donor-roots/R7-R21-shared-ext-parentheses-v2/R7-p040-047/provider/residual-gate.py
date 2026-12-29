import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');assert set(R)=={'r7_p032_shared_depth4','r7_p040_01','r7_p040_02'} and list(C)==[f'r7_p040_{i:02}'for i in range(3,41)]
def rawcheck(k,c,z,zipsha,raw):
 assert H(z.read_bytes())==zipsha
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in raw.items():
   ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_ACTUAL_PREFIX',k,c['sha256'],flush=True)
d=J('ACTUAL-DEPTH4.json');assert d['sourceRef']=='4809dca0c2c8b9e71d8eb52bdcac2df27b595edc' and d['actualAccepted']==1;r=d['rows'][0];k='r7_p032_shared_depth4';c=R[k];assert r['key']==k and r['run']==52572155523 and r['job']==162666791526 and r['sourceSHA']==c['sha256'] and r['guard'] and r['orderedAncestors']==[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
rawcheck(k,c,p/'provider-18164329990.zip',r['zipSHA'],r['rawSHA'])
d=J('ACTUAL-PREFIX.json');assert d['sourceRef']=='c448ab6d6512ca1f36c0c82b1888a02887d36cc9' and d['run']==52574395207 and d['artifact']==18166754198 and [k for k,v in d['accepted'].items()if v['verdict']=='accepted']==['r7_p040_01','r7_p040_02'] and len(d['unbegun'])==37
for k,r in d['accepted'].items():
 if r['verdict']!='accepted':continue
 c=R[k];assert r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 rawcheck(k,c,p/'provider-18166754198.zip',d['zipSHA256'],r['raw'])
seen=set()
for k,c in C.items():
 assert set(c['requires'])<=seen and not set(c['requires'])&set(R)
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen.add(k)
print('R7_P040_RESIDUAL_ACTUAL_PLAN',len(C),*C,flush=True)
