"""Run the pinned statement guard on the independent assembled theorem.
This is a modular Lean audit, not an OMA client verdict.
"""
from pathlib import Path
import sys,hashlib,subprocess,os
out,more,guard,ancestor=map(lambda x:Path(x).resolve(),sys.argv[1:])
def confirm(p,d):
    if hashlib.sha256(p.read_bytes()).hexdigest()!=d: raise ValueError(p)
confirm(guard,'026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f')
confirm(ancestor,'9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35')
target='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2'
prop=ancestor.read_text().split('\ndef H2 : Prop :=',1)[1].split('\ntheorem main',1)[0].strip()
if not (out/'SignedOdd.lean').read_text().startswith('import Std\ndef '+target+' : Prop :=\n'+prop+'\n'):
    raise ValueError('signed statement differs')
print(target,hashlib.sha256(prop.encode()).hexdigest())
source='import OriginalOdd\n'+guard.read_text()+'\n#oma_guard proof OMA.solution '+target+'\n'
(out/'GuardOdd.lean').write_text(source)
paths=[str(out)]+[str(out/i) for i in ['4221','4222','4223','42241']]+[str(more/i) for i in ['1','2','3','41','421']]
env={**os.environ,'LEAN_PATH':os.pathsep.join(paths)}
with (out/'GuardOdd.log').open('w') as f:
    subprocess.run(['lean','-j1','-s65536','GuardOdd.lean'],env=env,cwd=out,stdout=f,stderr=subprocess.STDOUT,check=True)
report=(out/'GuardOdd.log').read_text()
if report.strip()!='OMA guard: ok':raise RuntimeError(report)
print(report.strip())

