import pathlib,json,hashlib,sys,subprocess,tempfile,zipfile
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--source-only','--actual');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');I=J('IMMEDIATE-CASES.json');G=J('WARM-GROUPS.json');S=J('SOURCE-cases.json');group=J('HANDOFF-MANIFEST.json')['group'].lower()
assert set(G)=={group+'_dependent_chain'+i for i in ('02','03','01')} and g in G and len(C)==8 and set(C)==set(J('GROUPS.json')['held'])
assert len({k for keys in G.values()for k in keys})==8
for grp,keys in G.items():
 assert keys==[group+'_independent_'+i for i in {'02':['02','07','08'],'03':['03','09','10'],'01':['05','06']}[grp[-2:]]]
 for j,k in enumerate(keys):
  c=C[k];assert {a:b for a,b in c.items()if a not in ('requires','external_requires')}==S[k]
  expected=[x for x,v in S.items()if v['sha256']in c['ordered_proposed_ancestor_sha256']]
  assert set(expected)==set(c['requires']+c['external_requires']) and set(c['requires'])<=set(keys[:j]) and len(c['external_requires'])==1 and set(c['external_requires'])<=set(I)
  assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
  fs=c['inputs'];hs=c['ordered_proposed_ancestor_sha256']
  assert len(fs)==len(hs) and sha((p/c['file']).read_bytes())==c['sha256']
  for i,(f,h)in enumerate(zip(fs,hs)):
   b=(p/f).read_bytes();assert sha(b)==h
   if i:assert ('import OMAReductions.R_'+pathlib.Path(fs[i-1]).stem.replace('.','_')+'\n').encode()in b
  assert ('import OMAReductions.R_'+pathlib.Path(fs[-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
assert not set(C)&set(I)
ext={x for k in G[g]for x in C[k]['external_requires']};assert len(ext)==1;key=ext.pop()
subprocess.run([sys.executable,'-I',str(p/'independent-gate.py'),str(p),key],check=True)
if mode=='--source-only':
 print('C6_DEPENDENT_SOURCE_ONLY',g,'WAIT_STRICT_ACTUAL',key,*G[g],flush=True);sys.exit(0)
# Fail closed without independently sealed exact raw and ledger for the immediate parent.
ledger=J('ACTUAL-IMMEDIATE.json'); expectedrun={'r7':52568502924,'r21':52568507485}[group]; expectedref={'r7':'ef4085ce2d1e7fe897b8631604d549e97825601c','r21':'e4909ec5bb054e9fd45da30653b2a1672db91fbc'}[group]
r=[x for x in ledger['rows']if x['key']==key];assert len(r)==1;r=r[0]
c=I[key];assert r['run']==expectedrun and ledger['sourceRef']==expectedref and r['sourceSHA']==c['sha256'] and r['guard'] and r['subgoals']==2
assert r['orderedAncestors']==[[f,h]for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'])]
assert set(r['expectedChildren'])=={x['target']for x in C.values()if x['ordered_proposed_ancestor_sha256'][-1]==c['sha256']}
z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
with zipfile.ZipFile(z)as zz,tempfile.TemporaryDirectory()as t:
 q=pathlib.Path(t);assert zz.testzip()is None
 for f,h in r['raw'].items():
  ns=[n for n in zz.namelist()if n.endswith('/'+key+'/'+f)];assert len(ns)==1;b=zz.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),key,str(q)],check=True)
print('C6_DEPENDENT_ACTUAL_PLAN',g,key,*G[g],flush=True)
