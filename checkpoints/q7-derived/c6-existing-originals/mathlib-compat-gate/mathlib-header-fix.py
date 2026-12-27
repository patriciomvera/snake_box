import sys,hashlib
from pathlib import Path
# Explicit Nat.lt preserves exact same comparison and avoids Mathlib custom token notation.
rep=[('(hm : 0<m)','(hm : Nat.lt 0 m)',1),('(hi : i<m)','(hi : Nat.lt i m)',2),('(hj : j<m)','(hj : Nat.lt j m)',1),('by rw [trackLen];exact Nat.le_refl _','by rw [trackLen] <;> exact Nat.le_refl _',1)]
def patch(s):
 for old,new,k in rep:
  assert s.count(old)==k,(old,s.count(old),k);s=s.replace(old,new)
 return s
for x in sys.argv[1:]:
 f=Path(x);s=f.read_text();t=patch(s);out=Path('mathlib-fixed')/f.name;out.parent.mkdir(exist_ok=True);out.write_text(t)
 print(f.name,len(t.encode()),hashlib.sha256(t.encode()).hexdigest())
 assert len(t.encode())<=524288
