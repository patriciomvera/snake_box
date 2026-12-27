import hashlib,json,sys
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
s=Path('Gaps93.lean').read_text()
assert s.startswith(Path('../local-joins/Odd86.lean').read_text())
for k,r in json.loads(Path('positions.json').read_text()).items():
 b=(Path(sys.argv[1])/r['file']).read_bytes()
 assert sha(b)==r['parent']
 a=b.decode().split('def H'+k[-1]+' : Prop :=\n')[1]
 g=a.split('set_option')[0].strip() if k=='422' else a.split('\nFalse\n')[0]+'\nFalse'
 assert sha(g.encode())==r['statement']
 assert s.split('def Gap'+k+' : Prop :=\n')[1].split('\ntheorem fill'+k+' ')[0]==g
print('All 13 targets match their parents.')
