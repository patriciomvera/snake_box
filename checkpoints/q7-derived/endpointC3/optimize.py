import sys,re
from pathlib import Path
s=Path(sys.argv[1]).read_text()
s=re.sub(r'\bfrontier\b','q7Frontier',s).replace('i<min','i < min')
s=s.replace('endpoint (m:=m) (i:=j) right hj','@endpoint m c (f ∘ H.right) j right hj').replace('endpoint (m:=m) left (i:=Fin.last a)','@endpoint m a (f ∘ H.left) (Fin.last a) left')
assert s.count('@endpoint m ')==2 and len(s.encode())<=524288
if '--prefix' in sys.argv:
 s='import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\n'+s.split('\n',2)[2]
 s=s[:s.index('end C3Sat',s.index('theorem marked_ends'))]+'end C3Sat\nend\n#print axioms C3Sat.marked_ends\n'
sys.stdout.write(s)
