from pathlib import Path
import re
s=Path('../q7-derived/shared24/Standalone9.lean').read_text()
print('import Mathlib')
def mark(t):
 print('run_cmd do IO.FS.withFile "depth9.times" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+t+'")')
mark('start')
print(s.split('theorem p0 : pass e0')[0].split('\n',2)[2])
for i in [7+14*j for j in range(24)]:
 mark('node'+str(i))
 print(re.search(r'^theorem p'+str(i)+' : pass e.*$',s,re.M)[0])
 print('#print axioms Results9.p'+str(i))
print('end Results9\nend')
mark('finish')
