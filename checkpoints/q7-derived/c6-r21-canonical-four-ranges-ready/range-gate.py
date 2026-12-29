import json,sys,pathlib,hashlib,zipfile,tempfile,subprocess
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
rootkey='r21_canonical_h2_root'; root=J('ROOT-CASE.json')[rootkey]; a=J('SOURCE-AUDIT.json'); C=J('cases.json'); G=J('GROUPS.json'); d=J('ACTUAL-CANONICAL.json'); r=d['rows'][0]
assert d['actual']==d['expected']==1 and d['exactKeys']==[rootkey] and d['artifact']==18162803329 and d['run']==52562472038 and r['sourceSHA']==root['sha256'] and r['guard'] and r['orderedAncestors']==[{'file':pathlib.Path(f).name,'sha256':h} for f,h in zip(root['inputs'],root['ordered_proposed_ancestor_sha256'])]
assert r['expectedChildren']==[C[G[str(i)][0]]['target'] for i in range(1,5)]
assert sha((p/'ACTUAL-CANONICAL.zip').read_bytes())==r['zipSHA']=='ae9dafa8d61baee0492185edc782ac2e13c193917a458640bbe69e13c093a185'
with zipfile.ZipFile(p/'ACTUAL-CANONICAL.zip') as z,tempfile.TemporaryDirectory() as t:
 q=pathlib.Path(t);assert z.testzip() is None
 for f,h in r['raw'].items():
  ns=[n for n in z.namelist()if n.endswith('/'+rootkey+'/'+f)];assert len(ns)==1; b=z.read(ns[0]);assert sha(b)==h;dest=q/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),rootkey,str(q)],check=True)
subprocess.run([sys.executable,'-I',str(p/'root-plan.py'),str(p)],check=True)
assert len(C)==20 and len(G)==4 and set(G)==set('1234') and len({key for keys in G.values() for key in keys})==20 and set(C)=={key for keys in G.values()for key in keys}
for i,keys in G.items():
 assert len(keys)==5 and [C[k]['subgoals'] for k in keys]==[4,0,0,0,0]
 rows=a['records'][1+5*(int(i)-1):1+5*int(i)]
 for j,(k,rr) in enumerate(zip(keys,rows)):
  c=C[k];b=(p/c['file']).read_bytes();assert c['file']==rr['path'] and c['sha256']==rr['sha256']==sha(b) and c['subgoals']==rr['arity']
  ex=root['inputs']+[root['file']]+([C[keys[0]]['file']]if j else [])
  assert c['inputs']==ex and c['ordered_proposed_ancestor_sha256']==[sha((p/f).read_bytes()) for f in ex] and c['requires']==([keys[0]]if j else [])
  assert ('import OMAReductions.R_'+pathlib.Path(ex[-1]).stem.replace('.','_')+'\n').encode() in b
  assert c['target']==(pathlib.Path(ex[-1]).stem+f'.H{j or i}')
  assert c['file']==('reductions/'+c['target']+'.R1.lean' if not j else 'proofs/'+c['target']+'.lean')
  assert rr['lint']['ok'] and rr['lint']['file']==c['file'] and len(rr['lint'].get('hypotheses',[]))==c['subgoals']
assert g in G
print('R21_RANGE_PLAN',g,*G[g],flush=True)
