import concurrent.futures,hashlib,json,pathlib,sys,subprocess,re
plan=pathlib.Path(sys.argv[1]);expected=sys.argv[2];mode=sys.argv[3];shard=sys.argv[4];pkg=pathlib.Path(sys.argv[5]) if sys.argv[5] else None
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
data=plan.read_bytes();assert sha(data)==expected=='74a31877a1c38ff7ebcacb1f5c4ca784bc186aa2165063d75930e5e79b9a931d'
p=json.loads(data);assert p['schema']=='q7-triplea-hf-priority8-fixed-v1' and p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert p['lean']=='leanprover/lean4:v4.33.1' and p['fc']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert all(re.fullmatch('[0-9a-f]{40}',p[x]) for x in ['source_ref','claims_ref'])
assert all(re.fullmatch('[0-9a-f]{64}',p[x]) for x in ['source_manifest_sha256','source_sha_manifest_sha256','claims_sha256','source_audit_sha256'])
assert p['prefix']=='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'
C=p['cases'];G=p['shards'];P=p['pins'];flat=sum(G.values(),[]);assert 1<=len(G)<=20 and len(flat)==len(set(flat))==len(C) and set(flat)==set(C)
assert G=={'tripa_0052': ['tripa_0052'], 'tripa_0164': ['tripa_0164'], 'tripa_0063': ['tripa_0063'], 'tripa_0101': ['tripa_0101'], 'tripa_0059': ['tripa_0059'], 'tripa_0121': ['tripa_0121'], 'tripa_0125': ['tripa_0125'], 'tripa_0127': ['tripa_0127']} and set(C)=={'tripa_0101', 'tripa_0125', 'tripa_0127', 'tripa_0121', 'tripa_0063', 'tripa_0052', 'tripa_0059', 'tripa_0164'}
assert 'tripa_0245' not in C and all(len(v)==1 for v in G.values())
K=p['corrections'];assert set(K)==set(C) and p['corrected_ref']=='fec111ace797d1f4a49d8aea168c6168d05755ee'
targets=[x['target']for x in C.values()];assert len(targets)==len(set(targets))
excluded=set(p['excluded_accepted'])|set(p['excluded_reserved']);assert not excluded.intersection(targets)
for key,c in C.items():
 assert re.fullmatch(r'tripa_\d+',key) and c['target'].startswith(p['root']+'.R1.H') and c['subgoals']==0
 assert c['file']=='proofs/'+c['target']+'.lean' and c['sha256']==P[c['file']]['sha256'] and P[c['file']]['bytes']<=524288
 assert c['inputs'] and len(c['inputs'])==len(set(c['inputs'])) and pathlib.Path(c['inputs'][-1]).stem==c['target'].rsplit('.H',1)[0]
 assert all(f in P and f.startswith('reductions/') for f in c['inputs'])
for local,x in P.items():
 assert not pathlib.PurePosixPath(local).is_absolute() and '..' not in pathlib.PurePosixPath(local).parts
 assert re.fullmatch('[0-9a-f]{40}',x['ref']) and re.fullmatch('[0-9a-f]{64}',x['sha256']) and x['bytes']>0
 assert not pathlib.PurePosixPath(x['path']).is_absolute() and '..' not in pathlib.PurePosixPath(x['path']).parts
 if '/' in local:
  assert x['ref']==p['source_ref'] and x['path']==p['prefix']+('leaves/'+pathlib.Path(local).name if local.startswith('proofs/') else local)
 else:assert x['ref']=='1bad48cf51f521b85ebc401a9e80a0de29611089' and x['path']=='checkpoints/q7-terminal/'+local
if mode=='--plan':
 keys=flat if shard=='all' else G[shard]
 for key in keys:print('Q7_A_PLAN',shard,key,K[key]['corrected_sha256'],len(C[key]['inputs']),C[key]['target'])
 print('Q7_A_PLAN_TOTAL',len(C),len(G),len(keys))
 sys.exit(0)
assert mode=='--verify-only' and shard=='all';keys=flat
def fetch(ref,path,local,h,size=None,gitblob=None):
 f=pkg/local;f.parent.mkdir(parents=True,exist_ok=True)
 # Local audit transport only: previously fetched exact original or exact readback source.
 base=pathlib.Path('/tmp/q7-tripa-hf32.qAROE1Kc/pkg')
 if local.startswith('published/'):
  src=pathlib.Path('hf-priority8-fixed')/pathlib.Path(local).name
 else:src=base/local
 f.write_bytes(src.read_bytes())
 b=f.read_bytes();assert sha(b)==h and (size is None or len(b)==size) and (gitblob is None or blob(b)==gitblob),(path,local);return b
# Independent immutable metadata checks, including exact live/local exclusions pinned at activation.
manifest=json.loads(fetch(p['source_ref'],p['prefix']+'manifest.json','source-manifest.json',p['source_manifest_sha256']))
sums=fetch(p['source_ref'],p['prefix']+'SHA256SUMS','source-SHA256SUMS',p['source_sha_manifest_sha256'])
claims=json.loads(fetch(p['claims_ref'],p['prefix']+'LOCAL_CLAIMS.json','source-claims.json',p['claims_sha256']))
assert set(claims['accepted'])==set(p['excluded_accepted']) and {x['target'] if isinstance(x,dict) else x for x in claims['local_active_or_reserved']}==set(p['excluded_reserved'])
assert set(targets)<=(set(manifest['leaves'])-excluded) and len(targets)==8
mf={f.removeprefix('./'):h for h,f in (l.split() for l in sums.decode().splitlines())}
for key,c in C.items():
 t=c['target'];x=manifest['leaves'][t];assert x['sha256']==c['sha256'] and x['bytes']==P[c['file']]['bytes'] and 'leaves/'+t+'.lean' in mf and mf['leaves/'+t+'.lean']==c['sha256']
 # exact ordered ancestry from published reductions: six base followed by each R1 prefix.
 parts=t.split('.');derived=[]
 for i in range(1,len(parts)):
  if parts[i-1]=='R1':
   f='reductions/'+'.'.join(parts[:i])+'.lean'
   if f in mf:derived.append(f)
 assert derived==c['inputs'],key
 for f in derived:assert mf[f]==P[f]['sha256'],f
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
assert tools<=set(P)
needed=tools|{f for key in keys for f in [C[key]['file'],*C[key]['inputs']]}
def task(f):
 x=P[f];return f,fetch(x['ref'],x['path'],f,x['sha256'],x['bytes'],x.get('git_blob'))
with concurrent.futures.ThreadPoolExecutor(4) as pool:items=dict(pool.map(task,sorted(needed)))
for key in keys:
 c=C[key];t=c['target'];parent,h=t.rsplit('.H',1);body=items[c['file']]
 assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in body
 assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(f'OMA.R_{parent.replace(".","_")}.H{h}'.encode())+rb'\s*:=',body),t
 for i,f in enumerate(c['inputs']):
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in items[f],(key,f)
 assert c['sha256']==K[key]['original_sha256']
 old='by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]'
 head='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
 scope='set_option maxHeartbeats 4000000 in\n'
 src=body.decode();replacements=[]
 def fix(m):
  block=m[0]
  if old not in block:return block
  n=re.search(r'\(s := ([01])\)',block);assert n
  side=int(n[1]);pred=next(x for x in block.splitlines()if 'have hpred' in x)
  assert ('≠' in pred)==(side==1)
  new=("by\n        have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he" if side==0 else "by\n        have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne")
  assert block.count(old)==1;replacements.append(new)
  return block.replace(old,new,1)
 corrected=re.sub(r'^  · change[\s\S]*?(?=^  · change|\Z)',fix,src,flags=re.M)
 assert len(replacements)==K[key]['layer_rewrites'] and old not in corrected and src.count(head)==1
 added=scope+head not in corrected
 assert added==K[key]['scoped_heartbeat_added']
 if added:corrected=corrected.replace(head,scope+head,1)
 rev=corrected.replace(scope+head,head,1) if added else corrected
 for x in set(replacements):rev=rev.replace(x,old)
 assert rev==src
 b=corrected.encode();assert len(b)==K[key]['bytes'] and sha(b)==K[key]['corrected_sha256']
 published=fetch(p['corrected_ref'],K[key]['path'],'published/'+key+'.lean',K[key]['corrected_sha256'],K[key]['bytes'],K[key]['git_blob']);assert published==b
 (pkg/c['file']).write_bytes(b);c['sha256']=sha(b);P[c['file']]['sha256']=sha(b)
 print('Q7_A_LINEAGE',key,c['sha256'],*(P[f]['sha256']for f in c['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps({k:C[k]for k in keys},indent=2)+'\n')
hashes={f:P[f]['sha256']for f in needed};hashes.update({'source-manifest.json':p['source_manifest_sha256'],'source-SHA256SUMS':p['source_sha_manifest_sha256'],'source-claims.json':p['claims_sha256'],'cases.json':sha((pkg/'cases.json').read_bytes())})
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(hashes.items())))
(pkg.parent/'keys').write_text(''.join(k+'\n'for k in keys))
print('Q7_A_EXACT_STAGE',shard,len(keys),len(needed),'pinned files',flush=True)