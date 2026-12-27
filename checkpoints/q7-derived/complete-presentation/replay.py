"""Offline upper producer experiment. Run from a clean, private extraction."""
import gzip, hashlib, json, os, re, shutil, subprocess as sp, sys
from pathlib import Path as P
here=P(__file__).resolve().parent
data=here/'upper'
graph=json.loads((data/'graph.json').read_text())
groups=(data/'groups.txt').read_text().splitlines()
exports=(data/'exports.txt').read_text().splitlines()
seen=set()
for m,ds in graph.items():
 for dep in ds:
  if dep not in seen and dep.split('.')[0] not in ['Mathlib','Lean','Init','Std']: raise ValueError((m,dep))
 if not (data/'src'/(m+'.lean')).exists():raise ValueError(m)
 seen.add(m)
for g in groups:
 d=data/'cert'/g
 for f in ['p.cnf','root_ids','trim.py']:
  if f=='root_ids' and (d/'prepare.py').exists() and "open('root_ids','w')" in (d/'prepare.py').read_text():continue
  if not (d/f).exists():raise ValueError((g,f))
 if not any((d/f).exists() for f in ['p.lrat','p.lrat.gz']):raise ValueError(g)
print('ordered sources',len(graph),'certificate groups',len(groups),flush=True)
if sys.argv[1:]==['inventory']:sys.exit()
if len(sys.argv)!=2:sys.exit('usage: python3 replay.py /fresh/absolute/output')
if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in sp.check_output(['lean','--version'],text=True):raise RuntimeError('Lean version')
math=P(os.environ['MATH_ROOT']).resolve()
sp.run(['sha256sum','--quiet','-c',here/'mathlib.sha256'],cwd=math,check=True)
out=P(sys.argv[1]).resolve()
out.mkdir()
bank=out/'bank'
face=out/'face'
for p in [bank,face]:p.mkdir()
def check(src,m,d):
 print(m,flush=True)
 shutil.copyfile(src/(m+'.lean'),d/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=str(d)+':'+str(math),LEAN_NUM_THREADS='1')
 env.pop('LEAN_SRC_PATH',None)
 log=d/(m+'.log')
 with log.open('wb') as f:
  sp.run(['lean','-j1','-s65536','-o',m+'.olean',m+'.lean'],cwd=d,env=env,stdout=f,stderr=sp.STDOUT,check=True)
 if re.search('sorryAx|uses .sorry.|error[:(]',log.read_text()):raise ValueError(log)
for m in graph:
 for g in groups:
  if m==g+'Base' or re.fullmatch(g+'Part[0-9]+',m):
   c=out/g
   if not c.exists():sp.run([sys.executable,here/'makecert.py',data/'cert'/g,c],check=True)
   shutil.copyfile(c/'root_ids',bank/'root_ids')
   if m!=g+'Base':
    num=m[len(g)+4:]
    (bank/'parts').mkdir(exist_ok=True)
    packet=bank/'parts'/num
    if (c/'parts'/num).exists():shutil.copyfile(c/'parts'/num,packet)
    else:
     with gzip.open(c/'partsZ'/(num+'.gz')) as src,packet.open('wb') as dst:shutil.copyfileobj(src,dst)
   break
 check(data/'src',m,bank)
for m in exports:
 for f in bank.glob(m+'.*'):
  if f.suffix not in ['.lean','.log']:shutil.copyfile(f,face/f.name)
for m in 'Spec Minimum Five Six Seven Repeated Distinct Residual ApiFive ApiSeven HighClosed AuditUpper'.split():
 check(data/'face',m,face)
audit=(face/'AuditUpper.log').read_text()
if "'upperMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audit:raise ValueError(audit)
print(audit)
