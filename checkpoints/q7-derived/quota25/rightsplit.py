from pathlib import Path
import re,sys,ast
from compress25 import encode
d=int(sys.argv[1])
s=Path(f'G{d}_Start.lean').read_text()
r=ast.literal_eval(re.search('def rightK : List .* := (.*)',s)[1])
t=Path(f'Map{d}.lean').read_text()
refs=ast.literal_eval(re.search('def refs.* := (.*)',t)[1])
for i in range(len(refs)//len(r)):
    f=Path(f'G{d}_K{i}.lean')
    if f.with_suffix('.olean').exists():continue
    assert re.search(f'def leftK{i} : List .* := (.*)',s) and len(ast.literal_eval(re.search(f'def leftK{i} : List .* := (.*)',s)[1]))==1
    text='import JoinGrid\n'+f.read_text().split('def clues')[0].split('def subR')[0]
    blocks=[]
    for a in range(0,len(r),64):
        b=len(blocks)
        chunk=r[a:a+64]
        idx=i*len(r)+a
        code=encode(refs[idx:idx+len(chunk)])
        blocks.append(f'p{i}_{b}')
        text+=f'''def subR{i}_{b} : List (List N) := {chunk}
def bits{i}_{b} := {code}
theorem p{i}_{b} : Segment leftIds iso{d} (grid leftK{i} subR{i}_{b}) bits{i}_{b} := by decide +kernel
'''
    term=blocks[0]
    for x in blocks[1:]:term=f'(joinGrid {term} {x})'
    bits=' ++ '.join(f'bits{i}_{b}' for b in range(len(blocks)))
    f.write_text(text+f'''def clues{i} := {bits}
theorem piece{i} : Segment leftIds iso{d} (grid leftK{i} rightK) clues{i} :=
  {term}
#print axioms piece{i}
end Q6TwoAxis.Mid25.D{d}
''')
