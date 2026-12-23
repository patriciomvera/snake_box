import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text().splitlines()
k=next(i for i,v in enumerate(s) if v.startswith('theorem marked_ends '))
assert s[k-2]=='set_option maxHeartbeats 600000000 in'
s[k-2]='set_option maxHeartbeats 350000 in'
print('import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff')
print('\n'.join(s[2:s.index('end C3Sat',k)+2]))
