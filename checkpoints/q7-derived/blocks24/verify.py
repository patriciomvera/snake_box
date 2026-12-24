"""Verify accepted C3 receipts. Export only a fully checked family."""
from pathlib import Path
import json,hashlib,sys,re
D=Path(__file__).resolve().parent
T=D.parent.parent/'q7-terminal'
def sha(b):return hashlib.sha256(b).hexdigest()
cfg=json.loads((T/'cases.json').read_text())
dist=json.loads((D/'distribution.json').read_text())
def verify(k):
 blocks=dist[str(k)]
 unit='ranks' if k==3 else 'indices'
 assert sorted(v for b in blocks for v in b[unit])==list(range(1,12) if k==3 else range(348))
 donors=[m for b in blocks for m in b['donors']]
 assert len(set(donors))==len(donors)=={2:222,3:805,4:264}[k]
 files={}
 root=cfg[f'c3_edge24_{k}']
 for i in range(5):
  key=f'c3_block{k}_{i}'
  receipt=D/(key+'.json')
  if not receipt.exists(): continue
  job=json.loads(receipt.read_bytes())
  v=job['verdict']
  case=cfg[key]
  expected=root['target']+(f'.R1.H{i}' if i else '')
  f=('proofs/'+expected+'.lean') if i else ('reductions/'+expected+'.R1.lean')
  assert case['target']==expected and v['target']=='OMA.R_'+expected.rsplit('.H',1)[0].replace('.','_')+'.H'+expected.rsplit('.H',1)[1]
  assert case['file']==f==v['file'] and v['ok'] and v['verdict']=='accepted'
  assert v['prerequisite']=='reductions/'+Path(case['inputs'][-1]).name
  assert len(v.get('hypotheses') or [])==(0 if i else 4)
  assert 'OMA guard: ok' in v['log']
  a=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
  assert a and set(re.split(r',\s*',a[1].strip()))<={'propext','Classical.choice','Quot.sound'}
  b=(T/f).read_bytes()
  assert sha(b)==case['sha256']==job['sha256'] and len(b)<=524288
  assert all(sha((T/p).read_bytes())==job['inputs'][p] for p in case['inputs'])
  assert b.decode().splitlines()[:2]==['import '+v['imports'],'import Mathlib']
  assert 0<job['peak_bytes']<=12*1024**3
  files[f]=b
 print('C3.H1.H'+str(k),len(files),'of 5 accepted')
 return files
if __name__=='__main__':
 if len(sys.argv)==1:
  for k in (2,3):verify(k)
  import subprocess
  subprocess.run([sys.executable,str(D/"verify_split4.py")],check=True)
 else:
  if sys.argv[1]=="4":
   import subprocess
   raise SystemExit(subprocess.call([sys.executable,str(D/"verify_split4.py"),*sys.argv[2:]]))
  files=verify(int(sys.argv[1]))
  if len(files)!=5:raise SystemExit('Incomplete family, refusing export')
  out=Path(sys.argv[2]);out.mkdir(exist_ok=False)
  for f,b in files.items():
   (out/f).parent.mkdir(exist_ok=True)
   (out/f).write_bytes(b)
   print(sha(b),f)
