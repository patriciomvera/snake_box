"""Turn a saved CNF/LRAT pair into the original checker inputs, without a solver."""
import gzip,hashlib,os,shutil,subprocess,sys
from pathlib import Path
base=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
os.chdir(out)
os.environ.update(WRITE_PACKETS='1',PYTHONDONTWRITEBYTECODE='1')
def run(name):
 subprocess.run([sys.executable,name],check=True)
for name in ['p.cnf','p.lrat','trim.py','prepare.py','split.py','compact.py','fastmake.py']:
 if (base/name).exists():
  if name.endswith('.py'):shutil.copyfile(base/name,name)
  else:Path(name).symlink_to(base/name)
if not Path('p.lrat').exists():
 with gzip.open(base/'p.lrat.gz','rb') as f,open('p.lrat','wb') as g:shutil.copyfileobj(f,g)
Path('physical.py').write_text("""with open('p.cnf') as f:
    _,_,n,m=f.readline().split()
    C=[list(map(int,l.split()[:-1])) for l in f]
    assert len(C)==int(m)
""")
for name in ['compact.py','fastmake.py','trim.py','prepare.py','split.py']:
 if Path(name).exists():run(name)
for name in ['root_ids','partHashes']:
 if (base/name).exists() and Path(name).read_bytes()!=(base/name).read_bytes():raise ValueError(base.name+' '+name+' mismatch')
if Path('partHashes').exists():
 for line in Path('partHashes').read_text().splitlines():
  want,p=line.split()
  with gzip.open('partsZ/'+Path(p).name+'.gz','rb') as f:
   if hashlib.file_digest(f,'sha256').hexdigest()!=want:raise ValueError(p)
print('verified',base.name)
