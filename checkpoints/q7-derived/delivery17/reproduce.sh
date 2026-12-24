#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
work=$(mktemp -d)
echo "$work"
cp -R "$here/../halves/." "$work"
cp "$here"/*17.py "$work"
cd "$work"
python3 heavy17.py
python3 axes17.py
python3 - "$here/../../q7-terminal" <<'VERIFY'
from pathlib import Path
import json,sys,hashlib
t=Path(sys.argv[1])
cases=json.loads((t/'cases.json').read_bytes())
for tag,d,src in [('pair13_split',Path('.'),{0:'Bridge',1:'Leaf1',3:'Leaf3',4:'Leaf4'}),('three13_split',Path('three'),{0:'Bridge',1:'Sub',2:'Leaf2',3:'Leaf3',4:'Leaf4',5:'Class1'})]:
 for k,name in [*src.items(),('a0','Axes'),*((f'a{i}',f'Axis{i}') for i in range(1,5))]:
  row=cases[tag+str(k)]
  b=(d/(name+'.lean')).read_bytes()
  assert b==(t/row['file']).read_bytes() and hashlib.sha256(b).hexdigest()==row['sha256']
  print(tag+str(k),len(b),row['sha256'])
VERIFY
