import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
R=J('EXTERNAL-CASES.json');C=J('cases.json');k0='r7_next407923_h1_old4';k='r7_next407923_h1_small4_split';assert set(R)=={k0,k} and list(C)==[k+'_h'+str(i)for i in range(1,5)]
c=R[k]
d=J('ACTUAL-SPLIT.json');assert d['sourceRef']=='b9bf36d30826d9190bfb74ffa506f781e997ad51' and d['run']==52587645300 and d['job']==162720582692 and d['artifact']==18174685188 and d['zipSHA256']=='860fab0bb9498d3cf63ef87f4c48e6af859830cb75e0206f6aca01692c7ff9c4' and set(d['results'])=={k}
r=d['results'][k];assert r['verdict']=='accepted' and r['guard'] and set(r['axes'])<={'propext','Classical.choice','Quot.sound'} and all(c[f]==r[f]for f in ('target','file','sha256','subgoals','inputs','ordered_proposed_ancestor_sha256'))
assert c['sha256']=='8078ccc02ee7868dc10f82356af25fb556a8e2064faf3a8208e9571891f8b2b7' and c['subgoals']==4 and r['verdictSHA']=='e6a53af51f0ce5de97cd69a9614a55b9c1ec779c6d848d6eabc80685af6d3cf2'
def check(k,r,z,sha,raw):
 assert H(z.read_bytes())==sha
 with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
  q=pathlib.Path(t);assert zz.testzip()is None
  for f,h in raw.items():
   ns=[n for n in zz.namelist()if n==f or n==k+'/'+f or n.endswith('/'+k+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert H(b)==h;dest=q/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(q)],check=True)
check(k,r,p/'ACTUAL-SPLIT.zip',d['zipSHA256'],r['raw'])
d=J('ACTUAL-ROOT.json');r=d['results'][k0];assert r['guard'] and r['sourceSHA']==R[k0]['sha256'] and r['orderedAncestorSHAs']==R[k0]['ordered_proposed_ancestor_sha256'];check(k0,r,p/'ACTUAL-ROOT.zip',d['receiptSubsetZIP_SHA256'],r['rawSHA'])
for key,v in C.items():
 assert v['requires']==[] and v['subgoals']==0 and v['inputs']==c['inputs']+[c['file']] and v['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256']+[c['sha256']] and v['target']==c['target']+'.R1.H'+key[-1]
 for f,h in zip(v['inputs']+[v['file']],v['ordered_proposed_ancestor_sha256']+[v['sha256']]):assert H((p/f).read_bytes())==h
print('P14_FINAL4_STRICT_ACTUAL_PLAN',*C,flush=True)
