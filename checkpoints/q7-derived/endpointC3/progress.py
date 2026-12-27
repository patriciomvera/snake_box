from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text().splitlines()
print('import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff')
for i,l in enumerate(s[2:],3):
 if l.startswith('theorem OMA.solution'):break
 if l.startswith(('set_option maxHeartbeats','def ','section','end ')) and i>5540:
  print('run_cmd do IO.FS.withFile "markers" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+str(i)+'")')
 print(l)
