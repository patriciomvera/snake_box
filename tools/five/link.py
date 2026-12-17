import sys,json,contextlib,io
from pathlib import Path
a=Path(__file__).resolve().parent
n=sys.argv[1]; p='P'+n
o=json.load(open(a/'plans.json'))[n];root=o['root'];possible=o['keep']
k=root[1]==40
F='K' if k else 'Five'
pre='Higher.'+('K' if k else '')+'Fifth'
C=[l for l in open('p.cnf')][1:]
s=(a/'../old/link61.py').read_text()
s='import itertools as it\n'+s[s.index('proofs='):]
s=s[:s.index('possible=')]+"""add(pre+'.pick fit (by decide)')
"""+s[s.index('for x in possible:'):]
s=s[:s.index('for x,y in it.combinations([x')]+'''for x in range(64):
 if x not in root+possible:add(f'{pre}.gone h fit {x} (by decide)')
'''+s[s.index('for x,y in it.combinations([x'):]
if k:
 s=s[:s.index('for x,y in it.combinations(R')]+'''for j in [2,3]:
 for xs in it.combinations(R,j):
  if sum(max(1,mul(x)-1) for x in xs)<3:continue
  if j==3 and any(mul(x)>2 for x in xs):continue
  for us in it.product(*map(reg,xs)):add(('two' if j==2 else 'three')+' h '+' '.join(f'{x} {u}' for x,u in zip(xs,us))+' (by decide)')
'''+s[s.index("ct='"):]
s=s.replace('import ExactLast','import Fits' if not k else 'import KFits').replace('Reach61Roots',p+'Roots').replace('namespace Q7.FiveReach','namespace Q7.FiveReach.'+p+'Link\nopen '+p)
s=s.replace('[0,12,48,61] ⊆ d)',f'{root} ⊆ d) (fit : {pre}.Fits {root} {possible} d)').replace("+' h sub'","+' h sub fit'")
w=io.StringIO()
with contextlib.redirect_stdout(w):exec(s)
s=w.getvalue()
if k:s=s.replace('Five','K').replace('phaseTotal','phaseK')
Path(p+'Link.lean').write_text(s)
Path(p+'Closed.lean').write_text(f'''import {p}Link
import {p}Refutation
theorem Higher.checked{p} : Higher.Fifth.Done {root} {possible} := by
  apply {pre}.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact {p}.refutes _ (Q7.{F}Reach.{p}Link.linkRoots h sub fit)
#print axioms Higher.checked{p}
''')
