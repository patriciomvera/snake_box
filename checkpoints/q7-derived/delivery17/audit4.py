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
 required={root}
 good=[]
 def walk(t):
  if t not in rows:return False
  s=rows[t]
  done=True
  for i in range(1,s['subgoals']+1):
   child=t+'.R1.H'+str(i)
   required.add(child)
   if child in rows:assert rows[child]['inputs']==s['inputs']+[s['file']]
   done=walk(child) and done
  if done:good.append(t)
  return done
 done=walk(root)
 print(label,len(rows),'receipts,',len(pending),'pending files,',len(required-set(rows)),'direct gaps under accepted ancestors')
 if done:assert not pending and set(good)==set(rows)
 return done
prefix='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.'
for tag,i in [('even4_delivery',1),('odd4_delivery',2)]:
 label='C4.H2.H'+str(i)
 print(label,'complete' if audit(tag,label,prefix+'H'+str(i)) else 'open')
for manifest in sorted((D/'quota-batches').glob('C4-*.sha256')):
 h,name=manifest.read_text().split()
 path=manifest.with_name(name)
 assert digest(path.read_bytes())==h
 with zipfile.ZipFile(path) as z:
  assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))<=200
  for member in z.namelist():
   assert member.split('/')[0] in {'proofs','reductions'}
   assert z.read(member)==(T/member).read_bytes()
 print(name,h)
