import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');label=next(iter(C)).split('_')[1][1:];assert label in ('048','056');source_ref,artifact={'048':('6aa1853673788570ac01d1517ba88e59736be883',18169286122),'056':('71449f413535b8922d2bd4d92baacfe6f58c23a2',18167603609)}[label];assert set(R)=={'r7_p048_shared_depth4',f'r7_p{label}_01',f'r7_p{label}_02'} and list(C)==[f'r7_p{label}_{i:02}'for i in range(3,41)]
def rawcheck(k,c,z,zipsha,raw):
 assert H(z.read_bytes())==zipsha
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in raw.items():
   ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_ACTUAL_PREFIX',k,c['sha256'],flush=True)
d=J('ACTUAL-DEPTH4.json');assert d['actual']==1 and d['status']=='ACTUAL_ACCEPTED_ONLY';r=d['rows'][0];k='r7_p048_shared_depth4';c=R[k];assert r['sourceRef']=='6aa1853673788570ac01d1517ba88e59736be883' and r['key']==k and r['run']==52572155523 and r['job']==162666790995 and r['sourceSHA']==c['sha256'] and r['guard'] and r['orderedAncestors']==[dict(file=pathlib.Path(f).name,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
rawcheck(k,c,p/'provider-18165658899.zip',r['zipSHA'],r['raw'])
d=J('ACTUAL-PREFIX.json');assert d['sourceRef']==source_ref and d['run']==52575700280 and d['artifact']==artifact and [k for k,v in d['results'].items()if v['verdict']=='accepted']==[f'r7_p{label}_01',f'r7_p{label}_02'] and len(d['unbegun'])==37
for k,r in d['results'].items():
 if r['verdict']!='accepted':continue
 c=R[k];assert all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 rawcheck(k,c,p/f'provider-{artifact}.zip',d['zipSHA256'],r['raw'])
seen=set()
for k,c in C.items():
 assert set(c['requires'])<=seen and not set(c['requires'])&set(R)
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen.add(k)
print('R7_RESIDUAL_ACTUAL_PLAN',len(C),*C,flush=True)
