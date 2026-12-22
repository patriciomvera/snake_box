"""Offline check of the public source order. Does not invoke Lean."""
from pathlib import Path
import re
d=Path(__file__).resolve().parent
sources={'Common13':d.parent/'halves/Common13.lean'}
for m in 'QDefs QBase Kernel Sound Light'.split():
    sources[m]=d.parent/'middle26'/(m+'.lean')
for m in 'Capacity Quota Both Outer Force Link Sweep Debt Round25 Run25 Out25_00'.split()+(d/'more.txt').read_text().splitlines():
    if m in sources:raise ValueError(m)
    sources[m]=d.parent/'middle26/Spec.lean' if m=='Spec25' else d/(m+'.lean')
seen=set()
n=0
for m,p in sources.items():
    data=p.read_bytes()
    n+=len(data)
    for module in re.findall(r'(?m)^import ([\w.]+)',data.decode()):
        if module not in seen and module.split('.')[0] not in ('Mathlib','Lean','Std','Init'):
            raise ValueError((m,module))
    seen.add(m)
print(len(seen),'modules in import order,',n,'unmodified Lean source bytes')
