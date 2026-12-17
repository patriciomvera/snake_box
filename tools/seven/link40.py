from pathlib import Path as P
import json,sys,itertools as it
W=P(__file__).resolve().parent
n=sys.argv[1];o=json.load(open(W/'routes.json'))[n];root=o['root'];pairs=list(map(tuple,o['keep']));p='U'+n
possible=sorted(set(sum(o['keep'],[])))
C=[];proofs=[]
def add(s):proofs.append('('+s+')')
dec=' (by decide)'
h='h (total t) (fun {_ _} b => beforeF b)'
model=(W/'../bridge/slim5.py').read_text()
exec(model[model.index('def add'):model.index('possible=')].replace('add(','push('))
links=(W/'../old/link61.py').read_text().replace('if len(rows)<=32:', 'if len(rows)<=40:')
exec(links[links.index('for x in root:'):links.index('possible=')])
def clause(xs,ys):
 assert all(any(x not in a for x in xs) or any(y in a for y in ys) for a in pairs)
 push(*[-281-x for x in xs],*[281+y for y in ys])
 add(f'pc (p:=p) (t:=t) fit {xs} {ys} (by decide +kernel)')
for x in range(64):
 if x in root:continue
 push(-1-x,-65-x,281+x);add(f'bothC h {x}'+dec)
 if x not in possible:clause([x],[]);continue
 for b in [0,1]:push(-281-x,x+1+64*b);add(f'dblC h {x} {b}'+dec)
clause([],sorted(set(x for x,y in pairs)))
for x in possible:
 clause([x],[y for y in possible if tuple(sorted([x,y])) in pairs])
for pair in it.combinations(possible,2):
 if pair not in pairs:clause(list(pair),[])
for a in it.combinations(possible,3):
 if all(b in pairs for b in it.combinations(a,2)):clause(list(a),[])
for x in root:
 ns=[1+64*b+(x^1<<j) for b in range(2) for j in range(6)]
 push(*ns);add(f'leavePort h {x} (sub (by decide)) {ns} (by decide +kernel)')
for i in range(6):
 push(-65-(1<<i),*[1+(1<<j) for j in range(i)])
 add(f'orientC (d:=d) (t:=t) ori {1<<i} {[1<<j for j in range(i)]} (by decide)')
source=(W/'../bridge/count5.py').read_text().split('\n',1)[1]
exec(source[:source.index("print('p cnf'")].replace('18','20').replace('19','21').replace('add(','push('))
raw=len(C)
exec(links[links.index("ct='"):links.index('for mod in')].replace("g='Higher.Glued.'","g='Higher.Glued.VCount.'").replace('for i in range(128):',"g='Higher.Glued.'\nfor i in range(128):").replace("phaseTotal","phaseV").replace("range(1,19)","range(1,21)"))
for i in range(128):
 for x,z in it.combinations([1+(i^1<<j) for j in range(7)],2):
  for sign in [-1,1]:push(-x,-1-i,-z,sign*(1708+x),sign*(1708+z))
assert len(C)==len(proofs)
proofs=['(carry '+v+' (by decide +kernel))' for v in proofs]
for col in [0,1]:
 b=str(bool(col)).lower()
 def v(i,j):return 2860+col*352+i*11+j
 for i,x in enumerate(x for x in range(64) if x.bit_count()%2==col):
  for j in range(1,12):
   if i:
    push(-v(i-1,j),v(i,j));add(f'monoC {b} {i} {j} (by decide)')
   if j==1 or i:
    push(-345-x,*([-v(i-1,j-1)] if j!=1 else []),v(i,j));add(f'incC {b} {i} {x} {j} (by decide +kernel)')
 push(-v(31,11));add(f'limitC h {b}')
 for x in range(64):
  if x.bit_count()%2==col:push(-129-x,-v(31,10));add(f'endC h {x} {b} (by decide)')
assert len(C)==len(proofs)
if len(sys.argv)==2:
 print('p cnf 3564',len(C))
 for q in C:print(*q,0)
else:
 import io,contextlib
 assert [tuple(map(int,line.split()[:-1])) for line in open("p.cnf").readlines()[1:]]==C
 with contextlib.redirect_stdout(io.StringIO()) as buf:
  exec(links[links.index("def expr(rows)"):])
 s=buf.getvalue().replace('import ExactLast','import Colors').replace('import FiveLoss','').replace('Five','V').replace('Reach61Roots',p+'Roots').replace('namespace Q7.VReach','namespace Q7.VReach.'+p+'Link\nopen '+p)
 s=s.replace('(sub : [0,12,48,61] ⊆ d)',f'(ori : oriented p) (sub : {root} ⊆ d) (fit : Fit {root} {pairs} d)').replace(' h sub',' h ori sub fit').replace('18000000','160000000').replace('Roots (total t p d)','Roots (plus t p d)').replace(' (total t p d) :=',' (plus t p d) :=')
 P(p+'Link.lean').write_text(s)
 P(p+'Closed.lean').write_text(f'''import {p}Link
import {p}Refutation
theorem Higher.checked{p} : Higher.Seven.Done {root} {pairs} := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact {p}.refutes _ (Q7.VReach.{p}Link.linkRoots h ori sub fit)
#print axioms Higher.checked{p}
''')
