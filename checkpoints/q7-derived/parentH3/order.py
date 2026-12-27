"""Print module name and source, in import order, in the snake_box checkout."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent.parent
sources={}
for d in ('middle26','quota25','closed25','parentH3'):
 for f in (base/d).glob('*.lean'):
  if f.stem in sources: raise ValueError(f)
  sources[f.stem]=f
sources['Common13']=base/'halves/Common13.lean'
sources['Spec25']=base/'middle26/Spec.lean'
seen=set()
def visit(m):
 if m in seen or m.split('.')[0] in ('Mathlib','Lean','Init','Std'):return
 f=sources[m]
 for k in re.findall(r'^import ([\w.]+)',f.read_text(),re.M):visit(k)
 seen.add(m)
 print(m,f.relative_to(base))
visit('JoinAudit')
