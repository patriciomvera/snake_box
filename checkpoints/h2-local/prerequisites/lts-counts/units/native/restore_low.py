"""Expand only archived objects. Reuse same-name files after byte-hash comparisons."""
import sys, os, hashlib, shutil, subprocess, tarfile, io, zipfile
from pathlib import Path as P
def sha(data): return hashlib.sha256(data).hexdigest()
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def good(p,h):
    if digest(p)!=h: raise ValueError(f'hash mismatch {p}')
def verify(base, manifest):
    for line in manifest.read_text().splitlines():
        h,f=line.split(maxsplit=1)
        good(base/f,h)
def publish(target,name,data):
    n=P(name).name
    if not n.endswith('.olean'): return
    h=sha(data)
    dest=target/n
    if dest.exists(): good(dest,h); used[n]=(h,dest); return
    if n in used:
        if used[n][0]!=h: raise ValueError((n,h,used[n]))
        return
    shared=W/'import001247/objects'/n
    if shared.exists() and shared.stat().st_size==len(data) and digest(shared)==h:
        dest.symlink_to(shared)
    else:
        if shutil.disk_usage(target).free < len(data)+120*2**20: raise RuntimeError('disk cap')
        with dest.open('xb') as f: f.write(data)
    good(dest,h)
    used[n]=(h,dest)
def tar(d,f):
    with tarfile.open(fileobj=f,mode='r|*') as t:
        for m in t:
            if m.isfile() and m.name.endswith('.olean'): publish(d,m.name,t.extractfile(m).read())
W=P(sys.argv[1]).resolve()
base=W/'integration-4e7'
ram=P(sys.argv[2]).resolve()
stage=P(sys.argv[3]).resolve()
ram.mkdir(exist_ok=True); stage.mkdir(exist_ok=True)
if shutil.disk_usage(ram).free<800*2**20 and not (ram/'low').exists(): raise ValueError('need room')
d=ram/'low'; d.mkdir(exist_ok=True)
used={}
two=base/'c2-live'
verify(two,two/'Q7-crossing2-cache.sha256')
with subprocess.Popen(['cat',*sorted(two.glob('Q7-crossing2-cache.tar.zst.part???'))], stdout=subprocess.PIPE) as c:
    with subprocess.Popen(['zstd','-dc'],stdin=c.stdout,stdout=subprocess.PIPE) as z:
        tar(d,z.stdout)
        z.stdout.read()
        assert z.wait()==c.wait()==0
print('C2',len(used),flush=True)
bank=W/'Q7-C3-Linux-4e7f227/bank'
pins=W/'snake_box/src/three/complete/dependencies.sha256'
for p in (pins,W/'Q7-C3-Extended26.tar.xz.sha256',W/'Q7-ThreeClosed.tar.xz.sha256'):verify(bank,p)
for line in (pins.read_text()+(W/'Q7-C3-Extended26.tar.xz.sha256').read_text()+(W/'Q7-ThreeClosed.tar.xz.sha256').read_text()).splitlines():
    h,f=line.split()
    o=stage if ('Roll348' in f or 'Kai-donor' in f) else d
    if f.endswith('zip'):
        with zipfile.ZipFile(bank/f) as z:
            for a in z.namelist():
                if a.startswith('objects/') and a.endswith('.olean'): publish(o,a,z.read(a))
                if a.endswith('tar.xz') and 'Kai-donor' in f: tar(o,io.BytesIO(z.read(a)))
    else:
        with (bank/f).open('rb') as fp: tar(o,fp)
    print(f,len(used),flush=True)
for n in ['ThreeClosed','Q7TwoCrossingsFinal','AllCrossings']:
    print(n,used[n+'.olean'])
