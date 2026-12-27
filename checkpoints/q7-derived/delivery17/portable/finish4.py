"""Audit all donor objects from this local build and compile the exact odd target.
Use a clean build outside the repository. Local .ok files are resume markers only.
For independent replay, first run static4-replay.sh on every donor in fresh directories.
"""
import hashlib,os,re,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
more=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else out
def require(ok,what):
    if not ok:raise RuntimeError(str(what))
def check(p,digest):
    require(hashlib.sha256(p.read_bytes()).hexdigest()==digest,p)
def audit(p,decls):
    s=p.read_text()
    require(not re.search(r'\bsorry|error:|failed to compile',s),p)
    for n in decls:
        a=re.search(re.escape("'"+n+"' depends on axioms:")+r'\s*\[([^\]]*)\]',s)
        require(a and set(re.split(r',\s*',a[1].strip()))=={'propext','Classical.choice','Quot.sound'},n)
        print(a[0],flush=True)
version=subprocess.check_output(['lean','--version'],text=True).strip()
require('4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,version)
print(version)
paths=[str(out)]
total=size=0
for row in (here/'odd4.sha256').read_text().splitlines():
    digest,name=row.split()
    p=(more if name.split('/')[0] in ('1','2','3','41','421') else out)/name
    check(p,digest)
    if p.name!='STATIC.sha256':continue
    paths.append(str(p.parent))
    for line in p.read_text().splitlines():
        h,n=line.split()
        src=p.parent/n
        check(src,h)
        require(src.stat().st_size<=524288,src)
        total+=1
        size+=src.stat().st_size
        require(src.with_suffix('.ok').read_text().strip()==h and src.with_suffix('.olean').stat().st_size>0,src)
    require(src.stem.startswith("Discharge"),src)
    code=src.stem[9:]
    audit(src.with_suffix('.log'),['bridge'+code,'discharge'+code])
require(len(paths)==10,paths)
print('donor sources',total,'bytes',size,flush=True)
env={**os.environ,'LEAN_PATH':os.pathsep.join(paths)}
def compile_lean(mod):
    with (out/(mod+'.log')).open('w') as f:
        subprocess.run(['lean','-j1','-s65536','-o',mod+'.olean',mod+'.lean'],env=env,cwd=out,stdout=f,stderr=subprocess.STDOUT,check=True)
if not (out/'SignedOdd.olean').exists():compile_lean('SignedOdd')
audit(out/'SignedOdd.log',['DonorProof.assemble','DonorProof.coverage'])
compile_lean('OriginalOdd')
audit(out/'OriginalOdd.log',['OMA.solution'])

