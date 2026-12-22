"""Prepare a new odd or four-site chart from existing masks. No path search."""
import re,sys,subprocess as sp,shutil
from pathlib import Path as P
d=int(sys.argv[1]);src=P(sys.argv[2]).resolve()
assert d in [1,22,8201,134217750]
for f in ['chart25.py','layer-input.txt','adapt.py','grid.py','compress25.py','oddgrid.py','odd.py','periodic.py','combine.py']:
 shutil.copyfile(src/f,f)
# Order whole tuples, preserving every witness and its routing evidence.
items=P('layer-input.txt').read_text().splitlines(True)
items.sort(key=lambda s:tuple(map(int,s.split()[:2])))
P('layer-input.txt').write_text(''.join(items))
def run(*a):sp.run([sys.executable,*map(str,a)],check=True)
run('chart25.py',d)
file='odd.py' if d.bit_count()%2 else 'periodic.py'
if file=='periodic.py':
 P(file).write_text(P(file).read_text().replace('items),55','items),28').replace('j:j+55','j:j+28'))
run(file,d,360 if file=='odd.py' else 1)
run('combine.py',d)
values=[int(s.split()[1]) for s in items if int(s.split()[0])==d]
assert values and len(values)==len(set(values))
def tree(v):
 if len(v)==1:return '(.tip '+str(v[0])+')'
 n=len(v)//2
 return f'(.fork {v[n]} {tree(v[:n])} {tree(v[n:])})'
p=P(f'G{d}_Start.lean')
s='import Index25\n'+p.read_text()
prefix,rest=s.split('def leftIds := ',1)
line,rest=rest.split('\n',1)
p.write_text(prefix+'def leftIds := '+line+'\ndef tree : Keys := '+tree(values)+'\ntheorem treeOK : tree.vals = leftIds := by decide +kernel\n#print axioms treeOK\n'+rest)
for p in P('.').glob(f'G{d}_K*.lean'):
 s=p.read_text()
 assert s.count(':= by decide +kernel')==1
 p.write_text(s.replace(':= by decide +kernel',':= fromIndex treeOK (by decide +kernel)'))
