import json,pathlib,hashlib
v=pathlib.Path('candidate-v5.lean').read_text(); lines=v.split('\n')
r=json.loads(pathlib.Path('packed-repl.json').read_text()); repl={i:x for i,x in r}
body='\n'.join(lines[35:1552])+'\n'+'\n'.join(x for i,v in enumerate(lines[1600:5606],1600) if (x:=repl.get(i,v)) is not None)
leaf=pathlib.Path('packed-prefix.lean').read_text()+body+"\nend C6PackedCovered\ntheorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3.H1 := C6PackedCovered.covered\n"
p=pathlib.Path('packed-H1.lean');p.write_text(leaf)
print(len(p.read_bytes()),hashlib.sha256(p.read_bytes()).hexdigest())
