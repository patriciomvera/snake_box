#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export MID_OUT=$(mktemp -d) PYTHONDONTWRITEBYTECODE=1
echo "$MID_OUT"
cd "$here/../middle26"
python3 "$here/structural17.py"
python3 "$here/midsplit17.py"
python3 "$here/chop17.py"
python3 - "$here/../../q7-terminal" <<'VERIFY'
import hashlib,sys,json,os
from pathlib import Path
t=Path(sys.argv[1])
c=json.loads((t/'cases.json').read_text())
for i,k in enumerate(['Bridge','Sub','End','Axis1','Axis2','Axis3','Axis4']):
 rec=c[('failed_' if i==6 else '')+'mid26_delivery'+str(i)]
 b=(Path(os.environ['MID_OUT'])/(k+'.lean')).read_bytes()
 if b!=(t/rec['file']).read_bytes() or hashlib.sha256(b).hexdigest()!=rec['sha256']:raise ValueError(k)
 print('matched',k)
for j,k in enumerate(['Narrow','Part1','Bound2','Part3']):
 rec=c['mid26_delivery6_'+str(j)]
 b=(Path(os.environ['MID_OUT'])/(k+'.lean')).read_bytes()
 if b!=(t/rec['file']).read_bytes() or hashlib.sha256(b).hexdigest()!=rec['sha256']:raise ValueError(k)
 print('matched',k)
VERIFY
