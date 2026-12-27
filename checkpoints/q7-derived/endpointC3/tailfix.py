import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
a='theorem matches_ledger : residual = tested'
b='  simp [translate]\ndef Exact'
assert s.count(a)==s.count(b)==1
s=s.replace(a,a.replace('residual','C3Sat.residual')).replace(b,'''  change ((w i).xor (bits b i)).xor (bits b i) = w i
  cases w i <;> cases bits b i <;> rfl
def Exact''')
if '--slice' in sys.argv:
 s='import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\n'+s.split('\n',2)[2]
 s=s[:s.index('\n',s.index('theorem matches_ledger'))]+'\nend C3Joint\nend\nsection\n'+s[s.index('namespace C3Affine'):s.index('def Exact',s.index('namespace C3Affine'))].replace('open C3Rows C3Stem','open C3Rows')+'end C3Affine\nend\n#print axioms C3Joint.matches_ledger\n#print axioms C3Affine.move_ok\n'
sys.stdout.write(s)
