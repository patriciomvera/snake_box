import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');pins=J('ACTUAL-GATE-PINS.json');co=J('HOT-COHORT.json')
assert set(R)==set(pins) and set(R).isdisjoint(C) and len(R) in (1,2) and len(C) in (1,co['sourceScopes']-len(R))
for k,c in R.items():
 a=pins[k];lf=p/a['ledger'];assert H(lf.read_bytes())==a['ledgerSHA'];d=json.loads(lf.read_bytes());assert (d.get('status')=='ACTUAL_ACCEPTED_ONLY' or d.get('actualAccepted')==len(d['rows'])) and d['sourceRef']==a['sourceRef']
 r=[x for x in d['rows']if x['key']==k];assert len(r)==1;r=r[0]
 for f in ('run','job','artifact','zipSHA','verdictSHA'):assert r[f]==a[f]
 assert r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==c['subgoals'] and r['orderedAncestors'] in ([[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])],[dict(path=f,sha256=h)for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])])
 z=p/f'provider-{r["artifact"]}.zip';assert H(z.read_bytes())==r['zipSHA']
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in r.get('raw',r.get('rawSHA')).items():
   ns=[n for n in zz.namelist()if n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
 print('STRICT_ACTUAL_EXTERNAL',k,c['sha256'],flush=True)
seen={}
for k,c in C.items():
 assert not any(v['sha256']==c['sha256'] for v in R.values())
 expected={x for x,v in seen.items()if v['sha256'] in c['ordered_proposed_ancestor_sha256']}
 assert set(c['requires'])==expected
 assert all(v['sha256'] in c['ordered_proposed_ancestor_sha256'] for v in R.values())
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H((p/f).read_bytes())==h
 seen[k]=c
print('R7_HOT_ACTUAL_PLAN',*C,flush=True)
