import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text().splitlines()
k=next(i for i,v in enumerate(s) if v.startswith('theorem marked_ends '))
print('import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff')
for i in range(2,s.index('end C3Sat',k)+2):
 if i>k and s[i].startswith(('  obtain ','  subst ','  have ','  refine ','    intro ','    refine ','    rcases ','    have ','    change ','    omega','    · exact ','  · ')):
  indent=s[i][:len(s[i])-len(s[i].lstrip())]
  if not s[i].startswith(('    · ','  · ')):
   print(indent+'run_tac do IO.FS.withFile "tactics" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+str(i)+'")')
 print(s[i])
