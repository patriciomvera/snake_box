import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');co=J('HOT-COHORT.json')
P=J('ACTUAL-GATE-PINS.json'); assert len(R)==1 and set(R).isdisjoint(C) and len(C)==40 and set(R)==set(P)
for k,c in R.items():
 a=P[k];lf=p/'ACTUAL-EXTERNAL.json';assert H(lf.read_bytes())==a['ledgerSHA'];d=J('ACTUAL-EXTERNAL.json');r=d['results'][k]
 assert d['run']==52576000683 and d['artifact']==a['artifact'] and d['zipSHA256']==a['zipSHA256']
 assert r['verdict']=='accepted' and all(r[x]==c[x] for x in ('file','target','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
 z=p/f"provider-{d['artifact']}.zip";assert H(z.read_bytes())==d['zipSHA256']
 with zipfile.ZipFile(z) as zz,tempfile.TemporaryDirectory() as t:
  assert zz.testzip() is None
  q=pathlib.Path(t)
  for f,h in r['raw'].items():
   ns=[n for n in zz.namelist() if n.endswith('/'+k+'/'+f)];assert len(ns)==1
   b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_ACTUAL_EXTERNAL',k,c['sha256'],r['raw']['verdict.json'],flush=True)
seen={}
for k,c in C.items():
 assert not any(v['sha256']==c['sha256'] for v in R.values())
 expected={x for x,v in seen.items() if v['sha256'] in c['ordered_proposed_ancestor_sha256']}
 assert set(c['requires'])==expected
 assert all(v['sha256'] in c['ordered_proposed_ancestor_sha256'] for v in R.values())
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen[k]=c
print('R7_HOT_ACTUAL_PLAN',*C,flush=True)
