import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');co=J('HOT-COHORT.json');assert set(R).isdisjoint(C) and len(R)==1 and len(C) in (1,co['sourceScopes']-1)
k=next(iter(R));c=R[k];d=J('ACTUAL-DEPTH4.json');assert k in ('r7_p096_shared_depth4','r7_p112_shared_depth4') and d['sourceRef']=='c129948cb9a185db59ad3511b3366e55e0356da9' and d['run']==52576000683 and set(d['results'])=={k};r=d['results'][k]
assert d['artifact']=={'r7_p096_shared_depth4':18170125065,'r7_p112_shared_depth4':18167288468}[k] and r['verdict']=='accepted' and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
z=p/f'provider-{d["artifact"]}.zip';assert H(z.read_bytes())==d['zipSHA256']
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r['raw'].items():
  ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
seen={}
for key,row in C.items():
 assert c['sha256'] in row['ordered_proposed_ancestor_sha256'] and row['sha256']!=c['sha256']
 assert set(row['requires'])=={x for x,v in seen.items()if v['sha256'] in row['ordered_proposed_ancestor_sha256']}
 for f,h in zip(row['inputs']+[row['file']],row['ordered_proposed_ancestor_sha256']+[row['sha256']]):assert H((p/f).read_bytes())==h
 seen[key]=row
print('R7_LARGE_HOT_ACTUAL_PLAN',k,len(C),*C,flush=True)
