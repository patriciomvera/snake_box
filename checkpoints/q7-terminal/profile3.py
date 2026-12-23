import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text().splitlines()
assert s[1]=='import Mathlib'
print(s[1])
for i,l in enumerate(s[2:],3):
 if l.startswith('theorem OMA.solution'):break
 if i>5500 and l.startswith(('set_option maxHeartbeats','def ','section','end ','namespace ')):
  print('run_cmd do IO.FS.withFile "markers" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+str(i)+'")')
 print(l)
print('#print axioms C3Rank11.rank11_closed')
