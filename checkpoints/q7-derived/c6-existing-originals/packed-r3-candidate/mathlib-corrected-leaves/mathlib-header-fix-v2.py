import sys
from pathlib import Path
for x in sys.argv[1:]:
 p=Path(x);s=p.read_text();
 for old,new in [('exact chooseC _ _ labels.1 (by decide) ok','exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok'),('exact chooseC _ _ labels.2 (by decide) ok','exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok')]:
  assert s.count(old)==1;s=s.replace(old,new)
 p.with_suffix('.fixed.lean').write_text(s)
