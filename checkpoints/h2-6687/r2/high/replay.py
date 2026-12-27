"""Generate isolated Lean modules from the draft checker inputs, without external project imports."""
from pathlib import Path
from hashlib import sha1
import sys
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
x='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2'
ns='OMA.R_'+x.replace('.','_')
def read(folder,t):
    return (root/folder/(x+t+'.lean')).read_text()
def write(name,s):
    (out/(name+'.lean')).write_text(s)
def content(s,imports):
    lines=s.splitlines()
    assert lines[:2]==['import OMAReductions.'+imports[4:], 'import Mathlib']
    return '\n'.join(lines[2:])+'\n'
parent=read('reductions','')
raw=parent.encode()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='62b2449cfdae13a164b4ca4815c8403d1dc67cb0'
prop=parent[parent.index('def H2 : Prop :='):parent.index('theorem path_trace')]
write('Spec',(root/'oma_guard.lean').read_text()+'\nnamespace '+ns+'\n'+prop+'end '+ns+'\n')
def branch(name,prev,suffix,target,n):
    w=ns+suffix.replace('.','_')
    hyps=' '.join(w+'.H'+str(i+1) for i in range(n))
    body=content(read('reductions',suffix),target.rsplit('.',1)[0])
    write(name,'import '+prev+'\n'+body+f'\n#oma_guard reduction {w}.main {target} {hyps}\n#check {w}.main\n#print axioms {w}.main\n')
branch('Minimum','Spec','.H2.R1',ns+'.H2',3)
z=ns+'_H2_R1'
common='\n'.join((root/'common'/(n+'.lean')).read_text() for n in ['Projection','Wedge','Runs'])
assembled='import Five\nimport Six\nimport Seven\n\n'+common+'\n'
for i,m in enumerate(['Five','Six','Seven'],1):
    suf=f'.H2.R1.H{i}.R1'
    branch(m,'Minimum',suf,z+f'.H{i}',2 if i==3 else 3)
    if i==3:continue
    mod=z+f'_H{i}_R1'
    body=content(read('proofs',suf+'.H3'),mod).strip()
    assert body.startswith(common)
    write('Mono'+m,f'import {m}\n'+body+f'\n#oma_guard proof OMA.solution {mod}.H3\n#print axioms OMA.solution\n')
    leaf=m.lower()+'NoFork'
    assembled+=body[len(common):].replace('theorem OMA.solution :',f'theorem {leaf} :')+f'\n#oma_guard proof {leaf} {mod}.H3\n#print axioms {leaf}\n'
extended=common+''.join('\n'+(root/'common'/(n+'.lean')).read_text() for n in ['PairBound','Swapped','Structural'])
assembled='import Repeated\nimport Distinct\n'+assembled+'\n'+extended[len(common):]
for i,m in enumerate(['Repeated','Distinct'],1):
    suffix=f'.H2.R1.H3.R1.H{i}.R1'
    branch(m,'Seven',suffix,z+f'_H3_R1.H{i}',2)
    mod=z+f'_H3_R1_H{i}_R1'
    body=content(read('proofs',suffix+'.H1'),mod).strip()
    assert body.startswith(extended)
    write('Mono'+m,f'import {m}\n'+body+f'\n#oma_guard proof OMA.solution {mod}.H1\n#print axioms OMA.solution\n')
    leaf=m.lower()+'Missing'
    assembled+=body[len(extended):].replace('theorem OMA.solution :',f'theorem {leaf} :')+f'\n#oma_guard proof {leaf} {mod}.H1\n#print axioms {leaf}\n'
assembled+=(root/'Assembly.lean').read_text()
write('Residual',assembled)
