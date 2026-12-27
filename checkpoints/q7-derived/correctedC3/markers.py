from pathlib import Path
import sys
r=sys.argv[1]
s=Path('fixed'+r+'.lean').read_text().splitlines()
with open('Loc'+r+'.lean','x') as f:
 print('import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff',file=f)
 for i,l in enumerate(s[2:],3):
  if l.startswith('theorem OMA.solution'):break
  if l.startswith(('set_option maxHeartbeats','def ','section','end ')) and i>3700:
   print('run_cmd do IO.FS.withFile "position'+r+'" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+str(i)+'")',file=f)
  print(l,file=f)
