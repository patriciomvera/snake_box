import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');k='r7_next407923_h1_old4';key='r7_next407923_h1_small4_split';assert set(R)=={k} and set(C)=={key};c=R[k];candidate=C[key]
d=J('ACTUAL-ROOT.json');assert d['sourceRef']=='33ac07250d65e0ad57e1fefba30dc7378605cf48' and d['run']==52504926639 and d['job']==162435992702 and d['artifact']==18138163499 and d['originalZIP_SHA256']=='84c83414f017e6cf7ac599f1046f1eca2a5adb8a03bbfd55ebf657e03f69bff2' and set(d['results'])=={k}
r=d['results'][k];expected=J('EXPECTED-RAW-PARENT.json');assert all(r[f]==expected[f]for f in ('target','sourceSHA','sourceRef','key','job','orderedAncestorSHAs','verdictSHA','rawSHA','axioms','guard','children'))
assert r['guard'] and r['sourceSHA']==c['sha256'] and r['orderedAncestorSHAs']==c['ordered_proposed_ancestor_sha256'] and r['target']==c['target']
z=p/'ACTUAL-ROOT.zip';assert H(z.read_bytes())==d['receiptSubsetZIP_SHA256']=='acec92d5838cc39acaca6a2e0d2c7ea410074d70f52c4d91a513c989af3318fd'
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r['rawSHA'].items():
  ns=[n for n in zz.namelist()if n==f or n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;assert dest.resolve().is_relative_to(q.resolve());dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
assert candidate['sha256']=='8078ccc02ee7868dc10f82356af25fb556a8e2064faf3a8208e9571891f8b2b7' and candidate['subgoals']==4 and candidate['inputs']==c['inputs']+[c['file']] and candidate['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']] and candidate['target'] in r['children'] and candidate['requires']==[]
for f,h in zip(candidate['inputs']+[candidate['file']],candidate['ordered_proposed_ancestor_sha256']+[candidate['sha256']]):assert H((p/f).read_bytes())==h
print('R7_P14_CORRECTED_SOLE_ACTUAL_PLAN',key,candidate['sha256'],flush=True)
