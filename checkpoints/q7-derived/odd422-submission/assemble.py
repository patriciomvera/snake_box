"""Build C4.H2.H2 from public Git objects. Run in snake_box with a pinned source revision
and all three evidence revisions fetched. Writes a JSON manifest to stdout.
No checker dispatch. Missing local receipts do not authorize reruns.
"""
import collections,hashlib,json,subprocess,sys,re
if not __debug__:raise SystemExit("Use normal Python assertion checking")
src=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',src)
cs='3580c9ecfbd17ac55d4734e0942aa0e7839991b6'
hf='03add3d9870f796d427a715b33661699e0723a43'
native='5e71824b8f3b4de3c5c828579f1715afeb20b349'
pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*args):return subprocess.check_output(['git',*args]).decode().splitlines()
def idx(ref,path):
 return {p:oid.split()[2] for oid,p in (l.split('\t') for l in git('ls-tree','-r',ref+':checkpoints/'+path))}
proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def read(oid):
 proc.stdin.write((oid+'\n').encode());proc.stdin.flush()
 header=proc.stdout.readline().split()
 assert len(header)==3 and header[1]==b'blob',header
 b=proc.stdout.read(int(header[2]));assert proc.stdout.read(1)==b'\n'
 return b
def sums(b):return {p:h for h,p in (l.split(None,1) for l in b.decode().splitlines())}
prefix='odd4_delivery'
root='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2'
allgroups='42213 422124 42221 42222 42223 42224 42232 42233 42234 422411 422412 422413 422414'.split()
packs={};nodes={};files={};paths={};trees={};ev={}
dirs=set(git('ls-tree','-d','--name-only',src+':checkpoints'))
for g in ['0']+allgroups:
 p='q7-terminal' if g=='0' else 'q7-odd-'+g
 if p not in dirs:continue
 ix=idx(src,p)
 b=read(ix['cases.json']) if 'cases.json' in ix else b''.join(read(ix[n]) for n in sorted(ix) if n.startswith('cases.json.part'));s=read(ix['candidates.sha256' if g=='0' else 'SHA256SUMS'])
 h=sums(s)
 assert read(ix['oma-main.txt']).decode().strip()==pin
 if g!='0':assert h['cases.json']==sha(b)
 local={k[len(prefix):]:v for k,v in json.loads(b).items() if k.startswith(prefix)}
 assert g in local
 for k,v in local.items():
  assert k not in nodes and (g=='0' or k.startswith(g))
  assert v['sha256']==h[v['file']],k
  for f in [v['file']]+v['inputs']:
   assert files.setdefault(f,h[f])==h[f] and paths.setdefault(f,ix[f])==ix[f],(g,k,f)
  nodes[k]=v
 packs[g]=dict(path='checkpoints/'+p,tree=git('rev-parse',src+':checkpoints/'+p)[0],cases=sha(b),checksums=sha(s),nodes=len(local))
 trees[g]=local.keys()
seen=set();missing={};chain={}
def walk(k,t,ins,d):
 assert k not in seen,k
 if k not in nodes:
  assert k in allgroups,k
  missing[k]=dict(target=t,ancestorDigest=d);return
 seen.add(k);v=nodes[k];n=v['subgoals']
 assert n in [0,2,3,4] and v['target']==t and v['inputs']==ins,k
 assert v['file']==('reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'),k
 chain[k]=sha(bytes.fromhex(d+v['sha256']))
 for i in range(1,n+1):walk(('' if k=='0' else k)+str(i),t+'.R1.H'+str(i),ins+[v['file']],chain[k])
parents=nodes['0']['inputs']
assert parents==['parents/'+root.rsplit('.R1.H2',n)[0]+'.R1.lean' for n in (2,1)]
walk('0',root,parents,sha(b''.join(bytes.fromhex(files[a]) for a in parents)))
assert seen==nodes.keys() and set(missing)==set(allgroups)-packs.keys()
def valid(k,b):
 a=json.loads(b);v=nodes[k]
 match=re.search(re.escape("'"+a['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',a['log'])
 if not match or set(re.split(r',\s*',match[1].strip()))-{'propext','Classical.choice','Quot.sound'}:return False
 if a.get('target')!='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]:return False
 if len(a.get('hypotheses') or [])!=v['subgoals']:return False
 return a.get('ok') and a.get('file')==v['file'] and a.get('verdict')=='accepted' and not a.get('errors') and 'OMA guard: ok' in a.get('log','') and 'sorryAx' not in a['log'] and 'axioms within' in a.get('reason','')
def expected(k):
 v=nodes[k];return {f:files[f] for f in [v['file']]+v['inputs']}
ix=idx(src,'q7-derived/delivery17')
unmatched=[]
for k in trees['0']:
 p=prefix+k
 if p+'.verdict.json' not in ix:continue
 b=read(ix[p+'.verdict.json']);r=json.loads(read(ix[p+'.receipt.json']))
 if sha(b)==r['verdict_sha256'] and r['paths']==expected(k) and valid(k,b):ev[k]='registered'
 else:unmatched.append(k)
cx=idx(cs,'q7-derived/codespace-c4-receipts')
for f in sorted(cx):
 if not f.endswith('/verdict.json') or not f.startswith(prefix):continue
 p=f.split('/')[0]+'/';k=p[len(prefix):-1]
 hashes=sums(read(cx[p+'checked.sha256']))
 def checked(n):
  b=read(cx[p+n]);assert hashes[n]==sha(b);return b
 line=json.loads(checked('tests/lineage.json'))
 if line['rev']==pin and line['sha256']==nodes[k]['sha256'] and json.loads(checked('tests/ancestors.json'))['ok'] and valid(k,checked('verdict.json')):ev[k]='codespace'
 else:unmatched.append(k)
nx=idx(native,'q7-derived/odd421123432-native-accepted')
r=json.loads(read(nx['input-manifest.json']));k=r['group'][len(prefix):]
assert r['checker_commit']==pin and r['source_sha256']==nodes[k]['sha256']
assert [(a['source'],a['sha256']) for a in r['ancestors']]==[(a,files[a]) for a in nodes[k]['inputs']]
assert valid(k,read(nx['verdict.json']))
ev[k]='native'
hx=idx(hf,'q7-derived/c4-odd-4214-hf-receipts')
a=json.loads(read(hx['4214-CLOSURE-AUDIT.json']))
b=read(hx['prior220-reconciliation.json']);assert sha(b)==a['prior220_reconciliation_sha256']
prior=json.loads(b)
for r in prior['jobs']:
 k=r['key'][len(prefix):]
 assert r['accepted_job_status']=='success' and r['target']==nodes[k]['target'] and r['source_sha256']==nodes[k]['sha256']
 assert expected(k).items()<=prior['all_distinct_source_ancestor_sha256'].items()
 ev[k]='job-status'
for key,r in a['new_receipts'].items():
 k=key[len(prefix):]
 assert r['source_sha256']==nodes[k]['sha256']
 ev.setdefault(k,'4214-audit')
assert set(k for k in ev if k.startswith('4214'))==set(k for k in nodes if k.startswith('4214'))
import base64
recovered='29ebcc6d3cbfab68802026976a3a1236839e5168'
ixr=idx(recovered,'q7-derived/c4-odd-hf-recovered')
def entry(f):return json.loads(read(ixr[f+'.json']))
def recovered_raw(k):
 r=entry('complete/'+prefix+k)
 assert r['key']==prefix+k
 parts={f:base64.b64decode(b,validate=True) for f,b in r['files'].items()}
 for f,h in sums(parts['checked.sha256']).items():assert sha(parts[f])==h
 line=json.loads(parts['tests/lineage.json'])
 assert line['rev']==pin and line['sha256']==nodes[k]['sha256'] and json.loads(parts['tests/ancestors.json'])['ok']
 assert valid(k,parts['verdict.json']),k
 ev[k]='hf-raw'
a=entry('4212-42113-recursive-closure')
assert a['checkerPin']==pin
for g,r in a['closures'].items():
 active=set()
 for row in entry('prior-'+g+'-exact-jobs'):
  k=row['key'][len(prefix):]
  v=nodes[k]
  assert k not in active
  if row['key']==r['retainedNewGate']['key']:continue
  assert row['job_conclusion']==row['checker_step']=='success'
  assert row['candidate_blob']==paths[v['file']] and row['source_sha256']==v['sha256']
  assert row['target']==v['target'] and row['subgoals']==v['subgoals']
  assert row['ordered_inputs']==v['inputs'] and row['ordered_blobs']==[paths[f] for f in v['inputs']]
  active.add(k);ev.setdefault(k,'actions-success')
 gate=r['retainedNewGate'];k=gate['key'][len(prefix):]
 assert gate['ordered_input_sha256']==[[f,files[f]] for f in nodes[k]['inputs']]
 recovered_raw(k);active.add(k)
 assert len(active)==r['nodes'] and active=={k for k in nodes if k.startswith(g)}
a=entry('42221-provider-status-audit')
assert a['sourcePackageSHA256SUMS']==packs['42221']['checksums']
active=set()
for row in a['nodes']:
 k=row['key'][len(prefix):];v=nodes[k]
 assert k not in active and v['sha256']==row['source_sha256'] and v['subgoals']==row['subgoals']
 assert row['ordered_ancestor_sha256']==[files[f] for f in v['inputs']] and row['recursive_chain_digest']==chain[k],k
 job=a['jobs'][row['shard']]
 assert job['id']==row['job'] and job['status']['stage']=='COMPLETED'
 active.add(k)
 if row['rawEvidence']=='complete':recovered_raw(k)
 elif row['rawEvidence']=='partial':
  assert 'partial/'+prefix+k+'.json' in ixr
  ev[k]='hf-partial-completed'
 else:
  assert row['rawEvidence']=='not retained'
  ev[k]='hf-completed-only'
assert active==set(trees['42221'])
proc.stdin.close();assert proc.wait()==0
def unresolved(k):
 v=nodes[k];n=v['subgoals']
 if k not in ev:return [k]
 return [j for i in range(1,n+1) for c in [('' if k=='0' else k)+str(i)] for j in (unresolved(c) if c in nodes else [c])]
out=dict(original='C4.H2.H2',target=root,revision=src,oma=pin,packages=packs,initialParents={p:files[p] for p in parents},missingSources=missing,sourceComplete=not missing,officialClosure=False,receiptRefs=dict(registered=src,codespace=cs,native=native,subtree4214=hf,recovered=recovered),evidenceCounts=collections.Counter(ev.values()),unmatched=sorted(unmatched),firstEvidenceGaps=unresolved('0'),columns=['suffix','children','sourceSha256','orderedChainDigest','evidence'],nodes=[[k,nodes[k]['subgoals'],nodes[k]['sha256'],chain[k],ev.get(k,'unreconciled')] for k in sorted(nodes)])
out['reusePolicy']="Only genuine new reductions with two to four required hypotheses may carry common proved lemmas. Place them in the earliest unaccepted common ancestor under 524288 bytes, with each hypothesis at most 2000 characters. Keep only H definitions and proved theorems in the reduction. No other data definitions, structures, abbreviations, aliases or dummy splits. Import only the immediate required parent and optional Mathlib. Reuse helper proofs transitively. Freeze accepted ancestors and completed source lineages. No mathematical search or checker changes."
out['sharedLemmaRoots']={k:dict(geometry='013446' if k.startswith('4222') else '123444',helpers=['partition','subsetCount','ReplayFast.lsb_pow2'],status='source-indexed' if k in packs else 'pending') for k in ['42222','42223','42224','42233','42234']}
print(json.dumps(out,separators=(',',':'),sort_keys=True))

