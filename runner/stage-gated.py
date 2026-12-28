import sys,pathlib,json,hashlib,gzip,re,subprocess,urllib.request,shutil
planPath,expected,sourceDir,pkg,runner=map(str,sys.argv[1:])
sha=lambda b:hashlib.sha256(b).hexdigest()
planPath=pathlib.Path(planPath);raw=planPath.read_bytes();assert sha(raw)==expected
a=json.loads(raw);assert a['schema']=='q7-c6-balanced-free-pilot-v1'
g=a['donor'];assert g in ('R7','R21')
assert re.fullmatch('[0-9a-f]{40}',a['source_ref'])
src=pathlib.Path(sourceDir);assert subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()==a['source_ref']
p=src/'checkpoints/q7-derived/c6-balanced-full-source'/g;pkg=pathlib.Path(pkg);runner=pathlib.Path(runner)
d=gzip.decompress((p/'DORMANT-GROUPS.json.gz').read_bytes());assert sha((p/'DORMANT-GROUPS.json.gz').read_bytes())==a['group_manifest_sha256']
m=json.loads(d);C=m['cases'];G=m['groups'];assert m['expected_new_scope']==511
groot={'R7':'de1b11bd9753e4798faae0916aea99facc2c7730c408508ded202525e43eb5c1','R21':'e1e520f465fcd65e195322c84a0add735c6d607a246b1ff071e8644ca189309a'}[g]
assert m['root_source_sha256']==groot
lint=json.loads(gzip.decompress((p/'STATIC-LINT-AUDIT.json.gz').read_bytes()));assert lint['pass']==lint['n']==511 and lint['fail']==0
assert sha((p/'STATIC-LINT-AUDIT.json.gz').read_bytes())==a['static_lint_sha256']
keys=a['keys'];assert 1<=len(keys)<=2 and len(set(keys))==len(keys) and all(k in C for k in keys)
assert a['group']in G and set(keys)<=set(G[a['group']])
# Explicitly no accidental duplicate of already-completed or reserved targets.
assert not set(keys)&set(a.get('accepted',{})) and not set(keys)&set(a.get('reserved',[]))
byfile={c['file']:k for k,c in C.items()}
alldeps={byfile[f]for k in keys for f in C[k]['inputs']if f in byfile and byfile[f]not in keys}
assert alldeps==set(a['accepted']),('exact distinct ancestor gating',alldeps,set(a['accepted']))
for k in keys:
 assert all(keys.index(byfile[f])<keys.index(k)for f in C[k]['inputs']if f in byfile and byfile[f]in keys)
# Verify exact actual public raw receipts for root and all previously accepted ancestor reductions.
def get(ref,path):
 assert re.fullmatch('[0-9a-f]{40}',ref)
 assert path.startswith(('checkpoints/q7-derived/c6-whole-balanced-half-actual/','checkpoints/q7-derived/c6-balanced-pilot-actual/'))
 assert '..' not in pathlib.PurePosixPath(path).parts
 return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=60).read()
def check_receipt(r,source,anc,file=None,target=None):
 ref,path=r['ref'],r['path'].rstrip('/')
 v0=get(ref,path+'/verdict.json');l0=get(ref,path+'/tests/lineage.json');a0=get(ref,path+'/tests/ancestors.json');log=get(ref,path+'/lint.log');cl=get(ref,path+'/check.log')
 assert sha(v0)==r['verdict_sha256'];v=json.loads(v0);l=json.loads(l0);h=json.loads(a0)
 assert v['ok']and v['verdict']=='accepted'and 'OMA guard: ok'in v['log']and 'Client exit 0'in cl.decode()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in y.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for y in axes)
 assert l['sha256']==source and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and h['ok']and len(h['checked'])==4+len(anc)
 assert [x[2]for x in re.findall(r'(^|\n)Proposed ancestor (\S+) ([0-9a-f]{64})',log.decode())]==anc
 if file:assert v['file']==file
 if target:assert v['target']=='OMA.R_'+target.rsplit('.H',1)[0].replace('.','_')+'.H'+target.rsplit('.H',1)[1]
 print('GATED_ACTUAL',source,sha(v0),flush=True)
rootAnc=C[keys[0]]['ordered_ancestor_shas'][:3];rootFile=C[keys[0]]['inputs'][3]
check_receipt(a['root_receipt'],groot,rootAnc,rootFile)
for k,r in a['accepted'].items():
 c=C[k];check_receipt(r,c['sha256'],c['ordered_ancestor_shas'],c['file'],c['target'])
pkg.mkdir();hashes={}
for k in keys:
 c=C[k];srcs=[c['file']]+c['inputs'];hs=[c['sha256']]+c['ordered_ancestor_shas']
 for f,h in zip(srcs,hs):
  b=(p/f).read_bytes();assert sha(b)==h and len(b)<=524288
  q=pkg/f;q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():assert q.read_bytes()==b
  else:q.write_bytes(b)
  hashes[f]=h
 for j,f in enumerate(c['inputs']):
  if j:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][j-1]).stem.replace('.','_')+'\n').encode() in (pkg/f).read_bytes()
 assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (pkg/c['file']).read_bytes()
 print('SELECTED_EXACT',k,c['sha256'],*(c['ordered_ancestor_shas']),flush=True)
for f in ['check-leaves-local-transport.sh','check-leaves.sh','fetch-inputs.py','pins.py','validate.py','oma-main.txt','oma-objects.txt']:
 b=(runner/f).read_bytes();(pkg/f).write_bytes(b);hashes[f]=sha(b)
d=json.dumps({k:C[k]for k in keys},indent=2).encode()+b'\n';(pkg/'cases.json').write_bytes(d);hashes['cases.json']=sha(d)
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(hashes.items())))
(pkg.parent/'keys').write_text('\n'.join(keys)+'\n')
