from pathlib import Path as P
from hashlib import sha256
import sys,zipfile
def pack(mod,log,*extras):
 files=[P(log)]+[p for p in P('.').glob(mod+'.*') if p.suffix in ('.lean','.olean','.private','.server','.ir','.sig')]+list(map(P,extras))
 target=P('saved')/(mod+'.zip')
 if not target.exists():
  with zipfile.ZipFile(target,'x',zipfile.ZIP_DEFLATED) as z:
   for p in files:z.write(p)
   z.writestr('FILES.sha256',''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p}\n' for p in files))
 with zipfile.ZipFile(target) as z:
  assert z.testzip() is None
  for p in files: assert z.read(str(p))==p.read_bytes()
 print(sha256(target.read_bytes()).hexdigest(),target)
if __name__=='__main__':pack(*sys.argv[1:])
