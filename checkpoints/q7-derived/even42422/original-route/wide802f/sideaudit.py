from pathlib import Path
import json,hashlib,os,subprocess as sp,re,sys
d=Path('wide');oma=(d/'oma').resolve();k=sys.argv[1]
def sha(b):return hashlib.sha256(b).hexdigest()
pin='802f9f5af5322212e4719d7f482b750c29cf6ea6'
env=dict(os.environ,OMA_LINT_BASE=pin,OMA_LINT_MERGED='1')
def call(*a):return sp.check_output(a,cwd=oma,env=env)
assert call('git','rev-parse','HEAD').decode().strip()==pin
kit=d/'sidekit';kit.mkdir(exist_ok=True)
objects=[l for l in (d/'oma-objects.txt').read_text().splitlines() if len(l.split())==3]
for l in objects:
 blob,h,f=l.split();assert call('git','rev-parse',pin+':'+f).decode().strip()==blob and sha((oma/f).read_bytes())==h
(kit/'oma-objects.txt').write_text('\n'.join(objects)+'\n')
(kit/'oma-main.txt').write_text(pin+'\n')
v=json.load(open(d/(k+'.json')));target=v['target'];f='proofs/'+target+'.lean'
out=d/'sideaudit';out.mkdir(exist_ok=True)
rel='reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.lean'
assert not call('git','ls-tree','--name-only','HEAD','--',rel)
idx=json.load(open('index.json'));r=idx['nodes']
parentCase=json.load(open('collective/kit/cases.json'))['even4_delivery'+k[:9]]
items=[rel]+parentCase['inputs']+[parentCase['file']]
v['ordered_inputs']=json.load(open('collective/kit/scope.json'))['rows'][k[:9]]['ancestors']+[parentCase['sha256']]
for i in range(10,len(k)):
 items.append('reductions/'+idx['target']+''.join('.R1.H'+x for x in k[:i])+'.R1.lean')
 v['ordered_inputs'].append(r[k[:i]][1])
ch=v['ordered_inputs'][0]
for digest in v['ordered_inputs'][1:]:ch=sha(bytes.fromhex(ch+digest))
assert ch==v['inherited_chain']
for item in items[1:]:
 q=oma/'reductions'/Path(item).name
 if q.exists():continue
 src=Path('collective/kit')/item
 if not src.exists():src=Path('collective/parallel/kit')/item
 q.write_bytes(src.read_bytes())
(oma/f).write_bytes((d/(k+'.lean')).read_bytes())
hashes=['8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488']+v['ordered_inputs']
for name,h in zip(items,hashes,strict=True):
 b=(oma/'reductions'/Path(name).name).read_bytes();assert sha(b)==h
 (kit/name).parent.mkdir(exist_ok=True);(kit/name).write_bytes(b)
(kit/'proofs').mkdir(exist_ok=True);(kit/f).write_bytes((oma/f).read_bytes())
assert sha((kit/f).read_bytes())==v['source']
look=call('python3','-I','tools/lint.py','--base-paths',f).decode().splitlines()
assert f in look and not call('git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
(out/'lineage.json').write_text(json.dumps(dict(rev=pin,present=[],queried=look,sha256=v['source'],inputs=items,ancestors=hashes),indent=2)+'\n')
call('bash','tools/check.sh',f,str((out/'lint.json').resolve()),'--batch-lint-only')
l=json.load(open(out/'lint.json'))
assert l['ok'] and l['file']==f and l['theorem']=='OMA.solution' and l['target']=='OMA.R_'+target[:-3].replace('.','_')+target[-3:]
proj=d/'imports';(proj/'OMAReductions').mkdir(exist_ok=True,parents=True)
for p in (oma/'reductions').glob('*.lean'):
 q=proj/'OMAReductions'/('R_'+re.sub('[^A-Za-z0-9]','_',p.stem)+'.lean')
 if not q.exists():os.link(p,q)
r=call('python3','-I','tools/lint.py','--merged',str(proj.resolve()),l['imports'])
(out/'static-merged.json').write_bytes(r);print(len(json.loads(r)['checked']),len(items))
assert json.loads(r)['ok'] and len(json.loads(r)['checked'])==3+len(items)
(kit/'cases.json').write_text(json.dumps({'even4_delivery'+k:dict(file=f,sha256=v['source'],inputs=items,target=target,subgoals=0)},separators=(',',':'))+'\n')
(kit/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(kit))+'\n'for p in sorted(kit.rglob('*')) if p.is_file()and p.name!='SHA256SUMS'))
print(sha((kit/'SHA256SUMS').read_bytes()))

