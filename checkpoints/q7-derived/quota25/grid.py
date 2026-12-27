from pathlib import Path
from compress25 import encode
from itertools import combinations
import ast,re
d=2415919113
def side(c):
 return [list(a) for a in combinations([i for i in range(32) if not(d>>i&1) and i.bit_count()%2==c],5) if all(3<=sum((x^z).bit_count()==1 for x in a)<=4 for z in range(32) if d>>z&1 and z.bit_count()%2!=c)]
l=side(0);r=side(1)
print(len(l),len(r))
src=Path(f'Map{d}.lean').read_text()
refs=ast.literal_eval(re.search(r'def refs\d+ : List Nat := (.*)',src)[1])
def write(file,imports,s):
 Path(file+'.lean').write_text(''.join(f'import {m}\n' for m in imports)+'''namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
'''+s+'end Q6TwoAxis.Mid25\n')
s=re.search('def iso.*',src)[0]+f'\ndef leftIds := rows{d}.map Prod.fst\ndef rightK : List (List N) := {r}\n'
blocks=[]
for j in range(0,len(l),9):
 i=len(blocks);blocks.append(i)
 s+=f'def leftK{i} : List (List N) := {l[j:j+9]}\n'
 code=encode(refs[j*len(r):(j+9)*len(r)])
 write(f'GridK{i}',['GridStart'],f'''def clues{i} := {code}
theorem piece{i} : Segment leftIds iso{d} (grid leftK{i} rightK) clues{i} := by decide +kernel
#print axioms piece{i}
''')
left=' ++ '.join(f'leftK{i}' for i in blocks)
s+=f'''theorem leftOK : pool {d} false 5 = ({left}) := by decide +kernel
theorem rightOK : pool {d} true 5 = rightK := by decide +kernel
theorem groupOK : iso{d}.all (fun t => decide (Rule {d} t)) := by decide +kernel
'''
write('GridStart',['Split25',f'Input{d}'],s)
joined='(together '*(len(blocks)-1)+'piece0'+''.join(f' piece{i})' for i in blocks[1:])
codes=' ++ '.join(f'clues{i}' for i in blocks)
write('GridEnd',[f'Check{d}']+[f'GridK{i}' for i in blocks],f'''theorem gridOK : certified {d} 4 leftIds iso{d} ({codes}) := by
  refine ⟨groupOK,?_⟩
  have eq : menu {d} 4 = grid ({left}) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact {joined}

theorem route{d} : RoutedChart {d} 4 :=
  completeChart _ _ _ _ _ (by decide) pass{d} gridOK
#print axioms route{d}
''')
