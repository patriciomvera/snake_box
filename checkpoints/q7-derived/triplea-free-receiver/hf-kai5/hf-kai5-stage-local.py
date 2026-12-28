import hashlib,json,pathlib,sys,subprocess,re,concurrent.futures
plan=pathlib.Path(sys.argv[1]);expected=sys.argv[2];mode=sys.argv[3];shard=sys.argv[4];pkg=pathlib.Path(sys.argv[5]) if sys.argv[5] else None
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
data=plan.read_bytes();assert sha(data)==expected=='34090b6240622334757a44c2ed77752778d802b31dd06437f91122db5e75bffc'
p=json.loads(data);assert p['schema']=='q7-triplea-kai5-collective-hf-v1' and p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert p['lean']=='leanprover/lean4:v4.33.1' and p['fc']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert p['source_ref']=='73de6cabbb267f81a740c6e446e00caa5dab69ac' and p['manifest_ref']=='73de6cabbb267f81a740c6e446e00caa5dab69ac'
C=p['cases'];G=p['shards'];P=p['pins'];flat=sum(G.values(),[]);assert G=={'tripa_0005': ['repair_0005_00_00', 'repair_0005_01_00', 'repair_0005_02_00', 'repair_0005_03_00'], 'tripa_0178': ['repair_0178_00_00', 'repair_0178_01_00', 'repair_0178_02_00', 'repair_0178_03_00'], 'tripa_0154': ['repair_0154_00_00', 'repair_0154_01_00', 'repair_0154_02_00', 'repair_0154_03_00'], 'tripa_0118': ['repair_0118_00_00', 'repair_0118_01_00', 'repair_0118_02_00', 'repair_0118_03_00'], 'tripa_0226': ['repair_0226_00_00', 'repair_0226_01_00', 'repair_0226_02_00', 'repair_0226_03_00']} and shard in G and len(flat)==len(set(flat))==len(C)==20 and set(flat)==set(C)
assert set(p['original_groups'])==set(G)
assert sum(c['subgoals']==3 for c in C.values())==5 and sum(c['subgoals']==0 for c in C.values())==15
assert len({c['target']for c in C.values()})==20
byfile={c['file']:c for c in C.values()}
for key,c in C.items():
 assert re.fullmatch(r'repair_\d{4}_\d{2}_\d{2}',key) and c['group'] in p['original_groups'] and key in p['original_groups'][c['group']]
 t=c['target'];assert t.startswith(p['root']+'.R1.H') and c['subgoals'] in [0,3]
 f=c['file']; assert f==('reductions/'+t+'.R1.lean' if c['subgoals'] else 'proofs/'+t+'.lean')
 assert c['sha256']==P[f]['sha256'] and P[f]['bytes']<=524288
 assert P[f]['ref']==p['source_ref'] and P[f]['path']=='checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_'+key[7:11]+'/'+f
 assert c['subgoals']==3 or 0<c['live_steps']<=21813
 assert c['inputs'] and len(c['inputs'])==len(set(c['inputs'])) and pathlib.Path(c['inputs'][-1]).stem==t.rsplit('.H',1)[0]
 for f0 in c['inputs']:
  assert f0 in P and f0.startswith('reductions/')
  if f0 in byfile:assert byfile[f0]['subgoals']==3 and byfile[f0]['group']==c['group']
 for i,f0 in enumerate(c['inputs'][1:]):
  assert pathlib.Path(f0).stem.removesuffix('.R1').rsplit('.H',1)[0]==pathlib.Path(c['inputs'][i]).stem
for f,x in P.items():
 assert not pathlib.PurePosixPath(f).is_absolute() and '..' not in pathlib.PurePosixPath(f).parts
 assert re.fullmatch('[0-9a-f]{40}',x['ref']) and re.fullmatch('[0-9a-f]{64}',x['sha256']) and x['bytes']>0
 assert not pathlib.PurePosixPath(x['path']).is_absolute() and '..' not in pathlib.PurePosixPath(x['path']).parts
 if f in byfile:assert x['ref'] in [p['source_ref'],'ce3ff5203e434a367434d454fb5754b40052d649'] and re.fullmatch('[0-9a-f]{40}',x['git_blob'])
 elif '/' in f:
  assert (x['ref']=='88c9901f4f13422d8c7757fcabe3c54d4f8aae8e' and x['path']=='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'+f) or (x['ref']=='ce3ff5203e434a367434d454fb5754b40052d649' and x['path'].startswith('checkpoints/q7-derived/triplea-free-receiver/h4-heavy/source/') and x['path'].endswith('/'+f) and re.fullmatch('[0-9a-f]{40}',x['git_blob']))
 else:assert x['ref']=='1bad48cf51f521b85ebc401a9e80a0de29611089' and x['path']=='checkpoints/q7-terminal/'+f
keys=G[shard]
for g,ks in p['original_groups'].items():
 assert set(ks)==set(G[g]) and all(len(v)==4 for v in G.values())
for i,key in enumerate(keys):
 for f0 in C[key]['inputs']:
  if f0 in byfile:
   ancestor=next(k for k,v in C.items()if v['file']==f0);assert ancestor in flat and flat.index(ancestor)<flat.index(key)
   if ancestor in keys:assert ancestor in keys[:i]
if mode=='--plan':
 for key in keys:print('Q7_A_PLAN',shard,key,C[key]['sha256'],len(C[key]['inputs']),C[key]['target'])
 print('Q7_A_PLAN_TOTAL',len(C),len(G),len(keys));sys.exit(0)
def fetch(f):
 x=P[f];dest=pkg/f;dest.parent.mkdir(parents=True,exist_ok=True)
 src=pathlib.Path('kai5-source-cache')/f;dest.write_bytes(src.read_bytes())
 b=dest.read_bytes();assert sha(b)==x['sha256'] and len(b)==x['bytes'],f
 if 'git_blob' in x:assert blob(b)==x['git_blob'],f
 return f,b
claims_url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['claims_ref']+'/'+p['claims_path']
claims_file=pkg/'source-claims.json';claims_file.write_bytes(pathlib.Path('kai5-source-cache/claims.json').read_bytes())
cb=claims_file.read_bytes();assert sha(cb)==p['claims_sha256'];claims=json.loads(cb)
assert set(claims['available_for_kai_collective_packages']['leaf_ids'])==set(G)
reserved={x['target'] if isinstance(x,dict) else x for x in claims['local_active_or_reserved']};assert reserved==set(p['excluded_reserved']) and set(claims['accepted'])==set(p['excluded_accepted'])
assert not {C[ks[0]]['target']for ks in G.values()} &(reserved|set(claims['accepted']))
mf=pkg/'release-manifest.json';mf.write_bytes(pathlib.Path('kai5-source-cache/manifest.json').read_bytes());assert sha(mf.read_bytes())==p['manifest_sha256'];m=json.loads(mf.read_bytes());assert m['status']=='AVAILABLE_FOR_KAI' and m['checker_pin']==p['checker'] and len(m['packages'])==5
for x in m['packages']:
 ks=G[x['leaf_id']];assert C[ks[0]]['target']==x['parent_target'];assert [(P[C[k]['file']]['path'],C[k]['sha256'])for k in ks]==[(a['path'],a['sha256'])for a in [x['reduction'],*x['proofs']]]
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
assert tools<=set(P)
needed=tools|{f for key in keys for f in [C[key]['file'],*C[key]['inputs']]}
with concurrent.futures.ThreadPoolExecutor(4) as pool:items=dict(pool.map(fetch,sorted(needed)))
for key in keys:
 c=C[key];t=c['target'];parent,h=t.rsplit('.H',1);body=items[c['file']]
 assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in body
 target=f'OMA.R_{parent.replace(".","_")}.H{h}'.encode()
 if c['subgoals']:
  assert re.search(r'theorem\s+main\s*:\s*H1\s*→\s*H2\s*→\s*H3\s*→\s*'.encode()+re.escape(target)+rb'\s*:=',body)
  assert len(re.findall(rb'^def H[123] : Prop :=',body,re.M))==3
 else:assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(target)+rb'\s*:=',body)
 for i,f in enumerate(c['inputs']):
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in items[f],(key,f)
 print('Q7_A_LINEAGE',key,c['sha256'],*(P[f]['sha256']for f in c['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps({k:C[k]for k in keys},indent=2)+'\n')
hashes={f:P[f]['sha256']for f in needed};hashes['cases.json']=sha((pkg/'cases.json').read_bytes());hashes['source-claims.json']=p['claims_sha256'];hashes['release-manifest.json']=p['manifest_sha256']
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(hashes.items())))
(pkg.parent/'keys').write_text(''.join(k+'\n'for k in keys))
print('Q7_A_EXACT_STAGE',shard,len(keys),len(needed),'pinned files',flush=True)