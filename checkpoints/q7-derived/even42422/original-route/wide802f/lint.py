from pathlib import Path
import os,sys,hashlib,json,subprocess as sp
h=lambda b:hashlib.sha256(b).hexdigest()
pin='802f9f5af5322212e4719d7f482b750c29cf6ea6'
oma=Path('wide/oma')
def git(*a):return sp.check_output(['git','-C',oma,*a],text=True).strip()
assert git('rev-parse','HEAD')==pin
parent=Path('collective/oma/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.lean')
assert h(parent.read_bytes())=='8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488'
q=oma/'reductions'/parent.name
if not q.exists():q.write_bytes(parent.read_bytes())
assert h(q.read_bytes())==h(parent.read_bytes())
assert json.load(open(oma/'data/catalog.json'))['meta']['upstreamCommit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
r=json.load(open('collective/grouped/kit/cases.json'))
for key in sys.argv[1:]:
 b=Path('wide/'+key+'.lean').read_bytes()
 c=r['even4_delivery'+key]
 v=json.load(open('wide/'+key+'.json'))
 assert h(b)==v['source'] and len(b)<=1894400 and c['target']==v['target']
 for f,u in zip(c['inputs'],v['ordered_inputs'],strict=True):
  data=(Path('collective/grouped/kit')/f).read_bytes();assert h(data)==u
  p=oma/'reductions'/Path(f).name
  if not p.exists():p.write_bytes(data)
  assert h(p.read_bytes())==u
 f='proofs/'+c['target']+'.lean';dest=oma/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
 a=sp.run(['python3','-B','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin),capture_output=True)
 print(a.returncode,a.stderr.decode()[-220:],a.stdout.decode()[-240:])
 if a.returncode:print(json.loads(a.stdout)['errors'][:2]);sys.exit(1)
 l=json.loads(a.stdout)
 assert l['ok'] and l['file']==f and l['target']=='OMA.R_'+c['target'][:-3].replace('.','_')+c['target'][-3:] and l['type']=='step' and l['prerequisite']==c['inputs'][-1]
 Path('wide/'+key+'.lint.json').write_bytes(a.stdout)
 print(key,len(b),h(b),h(a.stdout))

