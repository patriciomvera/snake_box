"""One-time higher-bank expansion on a separate persistent Linux filesystem."""
from pathlib import Path
from zipfile import ZipFile
import hashlib, os, shutil, subprocess, sys
here=Path(__file__).resolve().parent
root,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
def require(test,label):
    if not test: raise SystemExit(str(label))
def digest(f):
    with f.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def verify(f,h):
    require(f.is_file() and digest(f)==h,f)
def publish(file,m,h,n):
    require(m.isidentifier(),m)
    dst=out/(m+'.olean')
    if dst.exists():
        verify(dst,h)
        return
    require(file.stat().st_size==n,file)
    verify(file,h)
    os.link(file,dst)
require(out.is_dir() and root.is_dir() and out!=root,'create a separate output directory')
require(subprocess.check_output(['findmnt','-n','-o','FSTYPE','-T',str(out)],text=True).strip() not in ('overlay','tmpfs','ramfs'),'need persistent storage')
require('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in subprocess.check_output(['lean','--version'],text=True),'wrong Lean')
rows=[l.split() for l in (here/'manifests/higher.tsv').read_text().splitlines()]
require(len(set(r[0] for r in rows))==len(rows)==4371,'higher index')
remaining=sum(int(n) for m,n,*_ in rows if not (out/(m+'.olean')).exists())
require(shutil.disk_usage(out).free>remaining+30*2**30,'insufficient free disk')
hashes={p:h for h,p in map(str.split,(here/'manifests/private-inputs.sha256').read_text().splitlines())}
for p in sorted({r[3] for r in rows}|{'higher/Higher-base.zip'}):verify(root/p,hashes[p])
for m,n,h,p,member in rows:
    dst=out/(m+'.olean')
    if dst.exists():
        verify(dst,h)
        continue
    stage=out/('stage-'+m)
    stage.mkdir(exist_ok=True)
    src=root/p
    if member!='-':
        with ZipFile(src) as z:
            data=z.read(member)
        src=stage/Path(member).name
        if src.exists():require(src.read_bytes()==data,src)
        else:
            with src.open('xb') as fp:fp.write(data)
    obj=stage/dst.name
    if src.suffix=='.ltar':
        if not obj.exists():subprocess.run(['leantar','-x',str(src)],cwd=stage,check=True)
    elif src.suffix=='.olean':
        if src!=obj and not obj.exists():shutil.copyfile(src,obj)
    else:raise ValueError(src)
    publish(obj,m,h,int(n))
with ZipFile(root/'higher/Higher-base.zip') as z:
    for h,p in map(str.split,z.read('BASE.sha256').decode().splitlines()):
        if not p.startswith('objects/') or not p.endswith('.olean'):continue
        m=Path(p).stem
        f=out/(m+'.olean')
        if f.exists():verify(f,h);continue
        data=z.read(p)
        require(hashlib.sha256(data).hexdigest()==h,p)
        with f.open('xb') as fp:fp.write(data)
print('Higher files verified. Lean audit still required.')
