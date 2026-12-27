"""Build C4.H2.H1 from public Git objects. Run in snake_box with a pinned source revision
containing the registered base and immutable proposed extensions. Writes a JSON manifest to stdout.
No checker dispatch. Missing local receipts do not authorize reruns.
"""
import collections,hashlib,json,subprocess,sys,re
if not __debug__:raise SystemExit("Use normal Python assertion checking")
src=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',src)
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
prefix='even4_delivery'
root='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1'
packs={};nodes={};files={};paths={};source={}
dirs=set(git('ls-tree','-d','--name-only',src+':checkpoints'))
for g in ['0','emergency','membership','42422442','42422443','42422444']:
 p={'0':'q7-terminal','emergency':'q7-even-emergency'}.get(g,'q7-even-42422-'+g)
 if p not in dirs:continue
 ix=idx(src,p)
 b=read(ix['cases.json']) if 'cases.json' in ix else b''.join(read(ix[n]) for n in sorted(ix) if n.startswith('cases.json.part'))
 s=read(ix['candidates.sha256' if g=='0' else 'SHA256SUMS'])
 h=sums(s)
 assert read(ix['oma-main.txt']).decode().strip()==pin
 if g!='0':assert h['cases.json']==sha(b)
 local={k[len(prefix):]:v for k,v in json.loads(b).items() if k.startswith(prefix)}
 for k,v in local.items():
  assert k not in nodes and (g in ['0','emergency','membership'] or k.startswith(g))
  assert v['sha256']==h[v['file']],k
  for f in [v['file']]+v['inputs']:
   assert files.setdefault(f,h[f])==h[f] and paths.setdefault(f,ix[f])==ix[f],(g,k,f)
  nodes[k]=v;source[k]=g
 packs[g]=dict(path='checkpoints/'+p,tree=git('rev-parse',src+':checkpoints/'+p)[0],cases=sha(b),checksums=sha(s),nodes=len(local))
seen=set();missing={};chain={}
def walk(k,t,ins,d):
 assert k not in seen,k
 if k not in nodes:
  assert k in ("42422442","42422443","42422444"),k
  missing[k]=dict(target=t,ancestorDigest=d);return
 seen.add(k);v=nodes[k];n=v['subgoals']
 assert n in [0,2,3,4] and v['target']==t and v['inputs']==ins,k
 assert v['file']==('reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'),k
 chain[k]=sha(bytes.fromhex(d+v['sha256']))
 for i in range(1,n+1):walk(('' if k=='0' else k)+str(i),t+'.R1.H'+str(i),ins+[v['file']],chain[k])
parents=nodes['0']['inputs']
assert parents==['parents/'+root.rsplit('.R1.H1',1)[0].rsplit('.R1.H2',1)[0]+'.R1.lean','parents/'+root.rsplit('.R1.H1',1)[0]+'.R1.lean']
walk('0',root,parents,sha(b''.join(bytes.fromhex(files[a]) for a in parents)))
assert seen==nodes.keys()
assert set(missing)=={'42422442','42422443','42422444'}-packs.keys()
print(json.dumps(dict(original='C4.H2.H1',target=root,revision=src,oma=pin,source_complete=not missing,official_verdict='pending',missing=missing,packages=packs,parents={a:files[a] for a in parents},columns=['package','source_sha256','ordered_chain_sha256','subgoals'],nodes={k:[source[k],v['sha256'],chain[k],v['subgoals']] for k,v in nodes.items()}),sort_keys=True,separators=(',',':')))
