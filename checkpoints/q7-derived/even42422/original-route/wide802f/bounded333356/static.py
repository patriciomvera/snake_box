from pathlib import Path
import json,hashlib,os,subprocess as sp,re,sys,shutil
d=Path('wide/split');oma=(d/'oma').resolve();root='4242244423233'
if not oma.exists():shutil.copytree('wide/oma',oma,ignore=shutil.ignore_patterns('proofs'))
(oma/'proofs').mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
pin='802f9f5af5322212e4719d7f482b750c29cf6ea6'
env=dict(os.environ,OMA_LINT_BASE=pin,OMA_LINT_MERGED='1')
def call(*a):return sp.check_output(a,cwd=oma,env=env)
assert call('git','rev-parse','HEAD').decode().strip()==pin
objects=Path('wide/oma-objects.txt').read_text().splitlines()
for l in objects:
 if len(l.split())!=3:continue
 blob,h,f=l.split();assert call('git','rev-parse',pin+':'+f).decode().strip()==blob and sha((oma/f).read_bytes())==h
base=json.load(open('wide/'+root+'.json'))
idx=json.load(open('index.json'))
u=json.load(open('wide/sideaudit/lineage.json'))
items=u['inputs'];hashes=u['ancestors']
assert len(items)==len(hashes) and u['sha256']==base['source']
r={}
for k in [root,root+'1',root+'2',root+'3']:
 h=idx['nodes'][k][1];t=idx['target']+''.join('.R1.H'+x for x in k)
 n=idx['nodes'][k][3]
 r[k]=dict(target=t,file='reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean',source=h,children=[k+str(j+1)for j in range(n)],ancestors=hashes[1:]+([] if k==root else [base['consumed'][root]]))
assert len(r[root]['children'])==3
proj=d/'imports';(proj/'OMAReductions').mkdir(exist_ok=True,parents=True)
for p in (oma/'reductions').glob('*.lean'):
 q=proj/'OMAReductions'/('R_'+re.sub('[^A-Za-z0-9]','_',p.stem)+'.lean')
 if not q.exists():os.link(p,q)
out=d/'audit';out.mkdir(exist_ok=True)
plan={};covered={}
for k in [root]+r[root]['children']:
 a=r[k];target=a['target'];f=a['file'] if k==root else 'proofs/'+target+'.lean'
 src=d/(k+'.lean')
 if k in [root,root+'3']:
  src.write_bytes(Path('collective/parallel/kit',a['file']).read_bytes());assert sha(src.read_bytes())==a['source']
  consumed={k:a['source']}
 else:
  v=json.load(open(d/(k+'.json')));assert v['target']==target and sha(src.read_bytes())==v['source'];consumed=v['consumed']
 assert not set(covered)&set(consumed);covered.update(consumed)
 b=src.read_bytes();assert len(b)<=(524288 if k==root else 1894400)
 assert not (oma/f).exists() or (oma/f).read_bytes()==b
 (oma/f).write_bytes(b)
 assert a['ancestors']==hashes[1:]
 for name,h in zip(items,hashes,strict=True):assert sha((oma/'reductions'/Path(name).name).read_bytes())==h
 look=call('python3','-I','tools/lint.py','--base-paths',f).decode().splitlines()
 assert f in look and not call('git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
 lf=out/(k+'.lint.json')
 call('bash','tools/check.sh',f,str(lf.resolve()),'--batch-lint-only')
 l=json.load(open(lf));print(k,l.keys(),l.get('target'),l.get('theorem'))
 assert l['ok'] and l['file']==f and l['target']=='OMA.R_'+target[:-3].replace('.','_')+target[-3:]
 if k!=root:assert l['theorem']=='OMA.solution'
 t=call('python3','-I','tools/lint.py','--merged',str(proj.resolve()),l['imports'])
 (out/(k+'.merged.json')).write_bytes(t)
 assert json.loads(t)['ok'] and len(json.loads(t)['checked'])==3+len(items)
 plan['even4_delivery'+k]=dict(file=f,sha256=sha(b),size=len(b),inputs=items[:],ordered_sha256=hashes[:],target=target,subgoals=3 if k==root else 0,consumed=consumed,lint_sha256=sha(lf.read_bytes()),merged_sha256=sha(t),aliases=len(re.findall(rb'  have X\w+:=',b)),claims=b.count(b'have good : Claims4'))
 if k==root:
  items.append(f);hashes.append(sha(b));q=proj/'OMAReductions'/('R_'+re.sub('[^A-Za-z0-9]','_',Path(f).stem)+'.lean')
  if not q.exists():os.link(oma/f,q)
assert covered==base['consumed']
(d/'scope.json').write_text(json.dumps(dict(checker=pin,rejected=base['source'],mode='HOLD static only',cases=plan),indent=2)+'\n')

