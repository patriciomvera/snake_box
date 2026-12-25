import sys,re,json,hashlib
from pathlib import Path
p=Path(sys.argv[1])
for k,v in json.loads(Path('u60-pin27.json').read_text())['inputs'].items():
 assert hashlib.sha256((p/k).read_bytes()).hexdigest()==v
def source(n):
 return re.sub('^(?:import |#print ).*\n','',(p/('U60a21'+n+'.lean')).read_text(),flags=re.M)
r=source('Roots')
s=source('Link')
assert list(map(int,re.findall(r'Valid f (\d+)',r)))==[int(row.split()[1]) for row in (p/'root_ids').read_text().splitlines()]
a='import UModel27\n'+r+'\n'+s+'\n#print axioms linkRoots\nend Q7.VReach.U60a21Link\n'
Path('U60Pin27.lean').write_text(a)
print(len(a.encode()))
