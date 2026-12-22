from pathlib import Path
import sys
n=int(sys.argv[1])
w=int(sys.argv[2])
s=Path('adapt.py').read_text().replace("'j+4'","'j+"+str(w)+"'").replace("'len(l),4'","'len(l),"+str(w)+"'")
exec(Path('oddgrid.py').read_text())
n=int(sys.argv[1])
p=Path(f'Input{n}.lean')
body=p.read_text()
head=body.split('def rows')[0]
items=body.split('List Item := [\n')[1].split(']\nend')[0].split(',\n')
blocks=[];checks=[]
for j in range(0,len(items),16):
 k=len(blocks)
 name=f'chunk{n}_{k}';m=f'C{n}_{k}'
 blocks.append(name);checks.append(m)
 Path(m+'.lean').write_text(f'import Input{n}\n'+head.split('\n',1)[1]+f'theorem ok{n}_{k} : {name}.all (routeTest {n}) := by decide +kernel\n#print axioms ok{n}_{k}\nend Q6TwoAxis.Mid25\n')
 if j==0:new=head
 new+=f'def {name} : List Item := [\n'+',\n'.join(items[j:j+16])+']\n'
p.write_text(new+f'def rows{n} := '+' ++ '.join(blocks)+'\nend Q6TwoAxis.Mid25\n')
Path(f'Check{n}.lean').write_text(''.join(f'import {m}\n' for m in checks)+head.split('\n',1)[1]+f'theorem pass{n} : rows{n}.all (routeTest {n}) := by\n  simp only [rows{n},List.all_append,'+','.join(f'ok{n}_{k}' for k in range(len(checks)))+f',Bool.and_self]\n#print axioms pass{n}\nend Q6TwoAxis.Mid25\n')
