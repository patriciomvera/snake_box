import zipfile,io,hashlib,json,sys
from pathlib import Path
group=sys.argv[1]
p=Path('/workspace/higher/resume/next/ExactSix')/(group+'-inputs.zip')
assert hashlib.sha256(p.read_bytes()).hexdigest()==json.load(open('/dev/shm/d25/Six57.json'))['inputs'][p.name]
Z=zipfile.ZipFile(p)
u=Path('ugraph.py').read_text()
u=u[u.index('def bm'):u.index('p=Path',u.index('roots=['))].replace("(p/'p.cnf').open()","io.TextIOWrapper(Z.open('p.cnf'))").replace('gzip.open(p/"p.lrat.gz","rt")',"io.TextIOWrapper(Z.open('p.lrat'))").replace('3564 16780','2132 53915').replace('3565','2133')
exec(u)
assert masks[goal]==0 and dict(roots)==dict(tuple(map(int,l.split())) for l in Z.read('root_ids').splitlines())
assert goal==int(Z.read('trim.log').splitlines()[1].split()[1])
print('matched',group,goal,len(roots))
bits={1+x+64*t:1 for x in [0,12,48,int(group[1:])] for t in (0,1)}
bits.update({193+x:1 for x in [0,12,48,int(group[1:])]})
exec('for i in range(len(base),n):'+Path('restrict26.py').read_text().split('for i in range(len(base),n):')[1].replace("'square60'","'fixed ports'"))
from collections import Counter
print(Counter(K[i] for i in range(len(base),n) if active[i] and B[i] and 193<=K[i]<=256).most_common(8))
