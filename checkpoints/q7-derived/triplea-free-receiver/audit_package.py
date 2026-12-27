import pathlib,hashlib,json,concurrent.futures,subprocess,re,sys,collections
P=pathlib.Path('.'); REF='88c9901f4f13422d8c7757fcabe3c54d4f8aae8e'; PREFIX='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'; REPO='https://raw.githubusercontent.com/patriciomvera/snake_box/'; CHECKER='26b4f6bc54ca49aa93a9f51111849daac01d9519'; TOOLREF='1bad48cf51f521b85ebc401a9e80a0de29611089'
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def get(ref,path):
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','2','--retry-all-errors','-fsSL',REPO+ref+'/'+path])
metadata={'manifest.json':'8de574f8d33f90fae0abe277ff961f5cee495760','SHA256SUMS':'43e6b1c33c7c5f4f94304ffae5058a598fbdfc99','LOCAL_CLAIMS.json':'2bb7b60a45b34941c52b12956180c05c0f43e328'}
for f,h in metadata.items():
 q=P/f
 if not q.exists():q.write_bytes(get(REF,PREFIX+f))
 assert blob(q.read_bytes())==h,f
m=json.loads((P/'manifest.json').read_text());c=json.loads((P/'LOCAL_CLAIMS.json').read_text());mf={p.removeprefix('./'):h for h,p in (l.split() for l in (P/'SHA256SUMS').read_text().splitlines())};assert mf['manifest.json']==sha((P/'manifest.json').read_bytes())
T=json.loads((P/'source-tree.json').read_text());tree={d+'/'+x['path']:x for d,arr in T.items() for x in arr};assert len(T['leaves'])==239==m['total_candidates']==len(m['leaves']) and len(T['reductions'])==139;assert all(x['type']=='blob' for x in tree.values());assert all(f in mf for f in tree)
for t,v in m['leaves'].items():
 f='leaves/'+t+'.lean';assert v['target']==t and v['sha256']==mf[f] and v['bytes']==tree[f]['size']<=524288,t
base=m['base_reductions'];assert len(base)==6 and all('reductions/'+f in tree for f in base);root=m['v22_root']+'.H2.R1.H1';assert all(t.startswith(root+'.R1.H') for t in m['leaves']);A=set(c['accepted']);R={x['target'] for x in c['local_active_or_reserved']};assert len(A)==c['accepted_count'] and A.isdisjoint(R);active=c['local_active'];assert active in R;S=set(m['leaves'])-(A|R);assert len(S)==c['available_for_kai']
# All original shard members + pilot partition the 239 leaves, with no overlap.
flat=[t for xs in m['shards'].values() for t in xs]+m['pilot'];assert len(flat)==len(set(flat))==len(m['leaves']) and set(flat)==set(m['leaves'])
# Ordered source chain derives from the exact immutable target syntactic ancestry.
def chain(t):
 ps=t.split('.'); out=[]
 for i in range(1,len(ps)):
  if ps[i-1]=='R1':
   f='.'.join(ps[:i])+'.lean'
   if 'reductions/'+f in tree:out.append(f)
 assert out[:len(base)]==base and out[-1]==t.rsplit('.H',1)[0]+'.lean',t
 return out
chains={t:chain(t) for t in m['leaves']};red_used={f for ch in chains.values()for f in ch};assert len(red_used)<=139
# Fetch/check every published candidate and every proposed ancestor ONCE, in memory only.
# No path search, no kernel runs, no external mutation. Exact Git blob and SHA256 pins required.
cache=P/'source-audit.json'
def audit(item):
 f,x=item;b=get(REF,PREFIX+f);assert len(b)==x['size'] and sha(b)==mf[f] and blob(b)==x['sha'],f;n=pathlib.Path(f).stem
 if f.startswith('leaves/'):
  parent,h=n.rsplit('.H',1);expected=f'OMA.R_{parent.replace(".","_")}.H{h}';assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in b,f; assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(expected.encode())+rb'\s*:=',b),f
 else:
  # Every own proposed reduction must import its immediate parent except the earliest official ancestor.
  body=n.removesuffix('.R1');assert body!=n
  if '.H' in body:
   parent=body.rsplit('.H',1)[0];assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in b,f
 return f,{'sha256':mf[f],'git_blob':x['sha'],'bytes':len(b),'source_guard':'exact textual target/import checked' if f.startswith('leaves/') else 'parent import checked'}
if cache.exists():auditrows=json.loads(cache.read_text());assert set(auditrows)==set(tree) and all(auditrows[f]['sha256']==mf[f] and auditrows[f]['git_blob']==tree[f]['sha'] and auditrows[f]['bytes']==tree[f]['size'] for f in tree)
else:
 auditrows={};partial=P/'source-audit.partial.jsonl'
 if partial.exists():
  for l in partial.read_text().splitlines():
   k,v=json.loads(l);assert k in tree and v['sha256']==mf[k] and v['git_blob']==tree[k]['sha'] and v['bytes']==tree[k]['size'];auditrows[k]=v
 with partial.open('a') as receipt, concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
  futs={ex.submit(audit,item):item[0]for item in tree.items()if item[0]not in auditrows}
  for f in concurrent.futures.as_completed(futs):
   k,v=f.result();auditrows[k]=v;receipt.write(json.dumps([k,v])+'\n');receipt.flush()
   if len(auditrows)%40==0:print('AUDIT_SOURCE_BYTES',len(auditrows),'/',len(tree),flush=True)
 cache.write_text(json.dumps(auditrows,indent=1)+'\n')
print('EXACT SOURCE+SHA+BLOB+IMPORT AUDIT',len(auditrows),flush=True)
# Rebalance all and only 225 unclaimed leaves across 20 deterministic shards; include unreserved pilots.
shards={k:[] for k in sorted(m['shards'])};loads={k:0 for k in shards}
for t in sorted(S,key=lambda t:(-m['leaves'][t]['live_steps'],-m['leaves'][t]['bytes'],t)):
 sh=min(shards,key=lambda x:(loads[x],len(shards[x]),x));shards[sh].append(t);loads[sh]+=max(1000,m['leaves'][t]['live_steps'])
for sh,xs in shards.items():xs.sort(key=lambda t:(m['leaves'][t]['bytes'],t))
assert set(sum(shards.values(),[]))==S and len(sum(shards.values(),[]))==len(S);assert len(shards)==20 and all(shards.values())
# Minimal pinned stage mapping, paths in plan are only public immutable sources.
toolpins={'check-leaves.sh':('83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8',5416),'validate.py':('df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1',3451),'fetch-inputs.py':('58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6',1531),'pins.py':('372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67',649),'oma-main.txt':('30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a',41),'oma-objects.txt':('f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909',2082)}
pins={k:{'ref':TOOLREF,'path':'checkpoints/q7-terminal/'+k,'sha256':h,'bytes':n}for k,(h,n)in toolpins.items()};cases={};groups={}
for sh,targets in shards.items():
 groups[sh]=[]
 for t in targets:
  key='tripa_'+str(m['leaves'][t]['idx']).zfill(4);assert key not in cases,key;f='proofs/'+t+'.lean';p='leaves/'+t+'.lean';pins[f]={'ref':REF,'path':PREFIX+p,'sha256':mf[p],'bytes':tree[p]['size'],'git_blob':tree[p]['sha']};inputs=[]
  for n in chains[t]:
   q='reductions/'+n;local=q;entry={'ref':REF,'path':PREFIX+q,'sha256':mf[q],'bytes':tree[q]['size'],'git_blob':tree[q]['sha']};assert local not in pins or pins[local]==entry;pins[local]=entry;inputs.append(local)
  cases[key]={'target':t,'file':f,'sha256':mf[p],'subgoals':0,'inputs':inputs,'live_steps':m['leaves'][t]['live_steps']};groups[sh].append(key)
plan={'schema':'q7-triplea-activation-v1','source_ref':REF,'prefix':PREFIX,'source_manifest_sha256':sha((P/'manifest.json').read_bytes()),'source_sha_manifest_sha256':sha((P/'SHA256SUMS').read_bytes()),'claims_ref':REF,'claims_sha256':sha((P/'LOCAL_CLAIMS.json').read_bytes()),'checker':CHECKER,'lean':'leanprover/lean4:v4.33.1','fc':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','root':root,'source_audit_sha256':sha(cache.read_bytes()),'excluded_accepted':sorted(A),'excluded_reserved':sorted(R),'cases':cases,'pins':pins,'shards':groups,'balanced_steps':loads}
p=P/'activation-plan.json';p.write_text(json.dumps(plan,indent=1)+'\n');print('PLAN',len(cases),len(groups),max(loads.values()),min(loads.values()),sha(p.read_bytes()),flush=True)
