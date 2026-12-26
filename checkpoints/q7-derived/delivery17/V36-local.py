from pathlib import Path as P
import json,hashlib
D=P.cwd()
q=P(__file__).resolve().parents[2]/'q7-terminal'
m=json.loads(P(__file__).with_name('V36-split.json').read_text())
cases=json.loads((q/'cases.json').read_text())
def source(i):
 b=(q/cases['vseven_delivery'+i]['file']).read_bytes()
 assert hashlib.sha256(b).hexdigest()==m['sources'][i]
 return b.decode()
goal=source('0')
ns=goal.split('namespace ')[1].splitlines()[0]
def stripped(n):return source(n).split('import Mathlib\n')[1]
(D/'Check36.lean').write_text('import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\ndef '+ns+'.H1 : Prop :=\n'+goal.split('def H1 : Prop :=\n')[1].split('def H2')[0]+stripped('1')+'\n#print axioms '+ns+'_H1_R1.main\n'+stripped('14')+'\n#print axioms OMA.solution\n')
assert hashlib.sha256((D/'Check36.lean').read_bytes()).hexdigest()==m['local_check']['sha256']
