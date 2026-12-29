import sys,pathlib,json,hashlib,subprocess,shutil,tempfile
D,idx,tr,base,wrapper,ov2,v3,oma,rparent,imm,dep,p=map(pathlib.Path,sys.argv[1:13]);label=sys.argv[13]
assert label in ('096','120');first={'096':'096','120':'112'}[label]
J=lambda f:json.loads(f.read_bytes());H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(*a):subprocess.run([sys.executable,'-I',*map(str,a)],check=True)
def cp(x,y):shutil.copyfile(x,y)
q=p.parent/('root-'+label)
run(wrapper/'materialize-root.py',idx,tr,base,q,oma,first)
# exact global dependent and immediate receipt ledgers, filenames rebound to explicit artifact ids only.
for a,n in [(imm,'IMMEDIATE'),(dep,'DEPENDENT')]:
 f=a/'ACTUAL-ACCEPTED.json';d=J(f);cp(f,q/f'ACTUAL-{n}.json')
 for v in d['rows']:
  z=a/f'provider-{v["artifact"]}.zip'
  if not z.exists():
   import base64;z=q/z.name;z.write_bytes(base64.b64decode((wrapper/(z.name+".b64")).read_bytes()))
  assert H(z)==v["zipSHA"]
  if z.parent!=q:cp(z,q/z.name)
cp(wrapper/'verify-new.py',q/'verify-new.py');run(wrapper/'root-gate.py',q)
run(wrapper/'materialize-hot.py',idx,tr,q,p,oma,label,'hot')
R=J(p/'EXTERNAL-CASES.json');C=J(p/'cases.json')
assert set(R)=={f'r7_p{first}_shared_depth4'} and len(C)==40
# Correct only the v2 already accepted bytes needed for re-audit.
m=ov2/f'R7-p{label}-{int(label)+7:03}'/'PATCH-MANIFEST.json';rows=J(m)['cases'];assert len(rows)==4
byf={v['file']:k for k,v in C.items()}
with tempfile.TemporaryDirectory() as t:
 out=pathlib.Path(t);run(ov2/'emit-exact-overlay.py',m,p,out,*rows)
 for r in rows.values():
  k=byf[r['file']];c=C[k];assert k in [f'r7_p{label}_{i:02}'for i in range(3,7)] and c['sha256']==r['oldSHA256']
  z=out/r['file'];assert H(z)==r['newSHA256'];cp(z,p/c['file']);c['sha256']=r['newSHA256']
# Whole final4 v3 candidate byte hashes checked against immutable global exact overlay.
M=J(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json');assert H(v3/'R7-FINAL-MAP-OVERLAY-MANIFEST.json').startswith('1357b1f6')
N={}
for i in range(1,41):
 k=f'r7_p{label}_{i:02}';c=C[k];c['requires']=[]
 if i<=36:R[k]=c;continue
 r=M['records'][c['target']];o=r['original'];assert all(c[f]==o[f] for f in ('target','file','sha256','subgoals')) and c['inputs']==[a['path']for a in o['orderedInputs']] and c['ordered_proposed_ancestor_sha256']==[a['sha256']for a in o['orderedInputs']]
 with tempfile.TemporaryDirectory() as t:
  z=pathlib.Path(t)/'corrected.lean';run(v3/'emit-final-map-overlay.py',p/c['file'],z,c['sha256'],r['newSha256']);cp(z,p/c['file'])
 c['sha256']=r['newSha256'];run(oma/'tools/lint.py','--code',p/c['file'])
 N[k]=c
assert len(R)==37 and len(N)==4 and set(N).isdisjoint(R)
for k,c in {**R,**N}.items():
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert H(p/f)==h
# Raw bundle copied verbatim, only actual prior and candidate identity declared.
for src,meta,name in [(rparent,'EXACT-ACTUAL.json','DEPTH4'),(D,'EXACT-ACTUAL-PREFIX.json','PREFIX')]:
 d=J(src/meta);cp(src/meta,p/f'ACTUAL-{name}.json');cp(src/f'raw-{d["artifact"]}.zip',p/f'{name}.zip')
(p/'EXTERNAL-CASES.json').write_text(json.dumps(R,indent=2)+'\n');(p/'cases.json').write_text(json.dumps(N,indent=2)+'\n')
cp(wrapper/'verify-hot.py',p/'verify-new.py');cp(wrapper/'run-hot.sh',p/'run-hot.sh')
print('R7_FINAL4_EXACT_SOURCE',label,len(R),*N)
