"""Use both complementary color demands, preserving the original menu order."""
from pathlib import Path
from itertools import combinations
import sys,re,ast
from compress25 import encode
d=int(sys.argv[1])
k=d.bit_count()
assert k in [1,3]
def side(c,n):
    return [list(a) for a in combinations([i for i in range(32) if not(d>>i&1) and i.bit_count()%2==c],n) if all(3<=sum((x^z).bit_count()==1 for x in a)<=4 for z in range(32) if d>>z&1 and z.bit_count()%2!=c)]
src=Path(f'Map{d}.lean').read_text()
refs=ast.literal_eval(re.search(r'def refs\d+ : List Nat := (.*)',src)[1])
def write(name,imports,s):
    header=''.join(f'import {m}\n' for m in imports)
    Path(f'G{d}_'+name+'.lean').write_text(header+f'''namespace Q6TwoAxis.Mid25.D{d}
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
'''+s+f'end Q6TwoAxis.Mid25.D{d}\n')
s=re.search('def iso.*',src)[0]+f'\ndef leftIds := rows{d}.map Prod.fst\n'
pieces=[]
proofs=[]
tables=[]
pos=0
for b,n in enumerate([(6+k)//2,(7+k)//2]):
    l=side(0,n)
    r=side(1,6+k-n)
    w=max(1,int(sys.argv[2])//len(r))
    print(d,n,len(l),len(r),w,flush=True)
    s+=f'def rightK{b} : List (List N) := {r}\n'
    group=[]
    for j in range(0,len(l),w):
        i=len(pieces)
        pieces.append(i)
        group.append(i)
        chunk=l[j:j+w]
        s+=f'def leftK{i} : List (List N) := {chunk}\n'
        size=len(chunk)*len(r)
        code=encode(refs[pos:pos+size])
        pos+=size
        write('K'+str(i),[f'G{d}_Start'],f'''def clues{i} := {code}
theorem piece{i} : Segment leftIds iso{d} (grid leftK{i} rightK{b}) clues{i} := by decide +kernel
#print axioms piece{i}
''')
    left=' ++ '.join(f'leftK{i}' for i in group)
    codes=' ++ '.join(f'clues{i}' for i in group)
    s+=f'''theorem leftOK{b} : pool {d} false {n} = ({left}) := by decide +kernel
theorem rightOK{b} : pool {d} true {6+k-n} = rightK{b} := by decide +kernel
'''
    tables.append(f'({codes})')
    term='piece'+str(group[0])
    for i in group[1:]:term=f'(together {term} piece{i})'
    proofs.append(term)
assert pos==len(refs)
write('Start',['JoinGrid',f'Input{d}'],s+f'theorem groupOK : iso{d}.all (fun t => decide (Rule {d} t)) := by decide +kernel\n')
tests=('if_neg (by decide),'*(k-1))+'if_pos (by decide)'
write('End',[f'Check{d}']+[f'G{d}_K{i}' for i in pieces],f'''theorem gridOK : certified {d} {k} leftIds iso{d} ({tables[0]} ++ {tables[1]}) := by
  refine ⟨groupOK,?_⟩
  rw [menu,{tests}]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid {proofs[0]} {proofs[1]}

theorem route{d} : RoutedChart {d} {k} :=
  completeChart _ _ _ _ _ (by decide) pass{d} gridOK
#print axioms route{d}
''')
