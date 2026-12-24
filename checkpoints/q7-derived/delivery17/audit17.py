"""Verify receipts, exact source and ancestor hashes, and original-target coverage."""
import re,sys,json,hashlib,zipfile
from pathlib import Path as P
if not __debug__:raise RuntimeError('assertions required')
D=P(__file__).resolve().parent
T=D.parent.parent/'q7-terminal'
cfg=json.loads((T/'cases.json').read_text())
digest=lambda b:hashlib.sha256(b).hexdigest()
def audit(tag,label,root):
 rows={};pending=[]
 for key,s in cfg.items():
  if not key.startswith(tag):continue
  assert s['target']==root or s['target'].startswith(root+'.R1.H')
  r=D/(key+'.receipt.json')
  if not r.is_file():pending.append(key);continue
  v=(D/(key+'.verdict.json')).read_bytes()
  rec=json.loads(r.read_bytes())
  assert rec['verdict_sha256']==digest(v)
  v=json.loads(v)
  assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log']
  assert v['file']==s['file'] and v['problem']==P(s['file']).stem
  tar=s['target'];p,j=tar.rsplit('.H',1)
  ns='R_'+p.replace('.','_')
  assert v['target']=='OMA.'+ns+'.H'+j and v['imports']=='OMAReductions.'+ns
  assert v['prerequisite']=='reductions/'+p+'.lean' and s['inputs'][-1].endswith('/'+p+'.lean')
  n=s['subgoals']
  assert len(v.get('hypotheses') or [])==n
  assert v['type']==('reduction' if n else 'step')
  assert v['theorem']==('OMA.R_'+tar.replace('.','_')+'_R1.main' if n else 'OMA.solution')
  a=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
  assert a and set(re.split(r',\s*',a[1].strip()))<={'propext','Classical.choice','Quot.sound'}
  assert rec['paths']=={f:digest((T/f).read_bytes()) for f in s['inputs']+[s['file']]}
  assert rec['paths'][s['file']]==s['sha256']
  assert len((T/s['file']).read_bytes())<=524288
  assert tar not in rows
  rows[tar]=s
 def walk(t):
  s=rows[t]
  yield s
  for i in range(1,s['subgoals']+1):
   child=t+'.R1.H'+str(i)
   assert rows[child]['inputs']==s['inputs']+[s['file']]
   yield from walk(child)
 if pending:
  print(label,'pending',*pending);return False
 assert len(list(walk(root)))==len(rows)
 print(label,'complete')
 if len(sys.argv)>1:
  path=P(sys.argv[1]);path.mkdir(exist_ok=True,parents=True)
  common=len(rows[root]['inputs']); batches={}
  for s in rows.values():
   stage=len(s['inputs'])-common+int(bool(s['subgoals']))
   batches.setdefault(stage,[]).append(s['file'])
  for stage,files in sorted(batches.items()):
   out=path/(label+'-stage'+str(stage)+'.zip')
   with zipfile.ZipFile(out,'x') as z:
    for f in sorted(files):
     z.writestr(zipfile.ZipInfo(f),(T/f).read_bytes(),compress_type=zipfile.ZIP_DEFLATED)
   with zipfile.ZipFile(out) as z:
    assert z.testzip() is None and set(z.namelist())==set(files)
    for f in files:assert z.read(f)==(T/f).read_bytes()
   print(digest(out.read_bytes()),out.name)
 return True
prefix='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.'
assert audit('pair13_split','C2.H2.H3',prefix+'H1.R1.H2.R1.H3')
assert audit('three13_split','C3.H3.H3',prefix+'H2.R1.H3.R1.H3')
assert audit('mid26_delivery','C2.H3.H2',prefix+'H1.R1.H3.R1.H2')
assert audit('solo25_delivery','C3.H2.H2',prefix+'H2.R1.H2.R1.H2')
