"""Check HEAD and tracked files of every pinned Lake package before using its build."""
import json,subprocess as sp
from pathlib import Path
m=json.loads(Path('lake-manifest.json').read_text())
for p in m['packages']:
    path=Path(m['packagesDir'])/p['name']
    if not (path/'.git').exists():raise SystemExit('Missing '+str(path))
    rev=sp.check_output(['git','-C',path,'rev-parse','HEAD'],text=True).strip()
    if rev!=p['rev']:raise SystemExit('Wrong pin '+p['name'])
    if sp.check_output(['git','-C',path,'status','--porcelain','--untracked-files=no']):
        raise SystemExit('Modified dependency '+p['name'])
    print(p['name'],rev)
