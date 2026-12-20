"""Same direct inputs & hash checks as units/native/restore_four.py.
Keep 235 + 64 recovered packets on disk. stream-lower.py handles only
the 106 selected packets whose original hash pins are verified below.
"""
import sys, os, hashlib, shutil, subprocess as sp, tarfile, collections
from pathlib import Path as P
W,ram,stage=[P(x).resolve() for x in sys.argv[1:]]
I=W/'integration-4e7'
d=ram/'four'
def sha(f):
    with f.open('rb') as fp: return hashlib.file_digest(fp,'sha256').hexdigest()
def rows(p): return [s.split() for s in (I/p).read_text().splitlines() if s.strip()]
def good(p,h):
    if sha(p)!=h: raise ValueError(str(p))
def linked(p,h):
    good(p,h)
    dst=d/p.name
    if dst.exists(): good(dst,h)
    else: dst.symlink_to(p)
fix=I/'link-fix'
for h,f in rows('link-fix/fixed.sha256'):
    if f.endswith('.olean'): linked(fix/f,h)
for f,p,n,h in rows('four-direct.tsv'):
    if f in ('Roots.olean','Link.olean','Part014.olean') or (fix/f).exists(): continue
    p=W/P(p).relative_to("/workspace")
    assert P(p).name==f and P(p).stat().st_size==int(n)
    linked(P(p),h)
print('C4 direct paths and collision fixes verified',len(list(d.glob('*.olean'))),flush=True)
stage235={m+'.olean':(int(n),h) for m,f,n,h in rows('stage235.tsv')}
group=collections.defaultdict(dict)
for a,m,h in rows('matched-staging.tsv'):
    assert h==stage235[m][1]
    group[a][m]=stage235[m]
assert len(stage235)==sum(map(len,group.values()))==235
assert sp.check_output(['leantar','--version'],stderr=sp.STDOUT).strip().startswith(b'leantar 0.1.20')
saved=I/'recovered-c4'
for h,f in rows('recovered-c4/SHA256SUMS'):good(saved/f,h)
sz={s[1]+'.olean':int(s[2]) for s in rows('c4progress.log') if len(s)==4 and s[1].startswith('Z')}
required={m:(sz[m],h) for h,m in rows('required-four.sha256')}
assert len(required)==170
schedule=P(__file__).with_name('park106.tsv').read_text().splitlines()
park={m+'.olean':(int(n),h) for m,n,h in map(str.split,schedule)}
assert len(park)==106 and sum(v[0] for v in park.values())==2465308024
for m,v in park.items():
    assert required.pop(m)==v
    for p in [ram/'low',stage,ram/'root',I/'shared-counts/private-defs',I/'shared-counts/diagnostic',d]:
        if (p/m).exists():good(p/m,v[1])
assert len(required)==64
needed=sum(n+4096 for m,(n,h) in {**stage235,**required}.items() if not (d/m).exists())
print('C4 space',needed,shutil.disk_usage(d).free,flush=True)
assert shutil.disk_usage(d).free>needed+120*2**20
for a,sub in group.items():
    if not all((d/m).exists() for m in sub):
        with sp.Popen(['zstd','-dc',W/(a+'.tar.zst')],stdout=sp.PIPE) as z:
            with tarfile.open(fileobj=z.stdout,mode='r|') as t:
                for info in t:
                    m=P(info.name).name
                    if m not in sub or (d/m).exists(): continue
                    assert info.isfile() and info.size==sub[m][0]
                    with (d/m).open('xb') as f:shutil.copyfileobj(t.extractfile(info),f)
            z.stdout.read()
            assert z.wait()==0
    for m,(n,h) in sub.items(): good(d/m,h)
    print('verified',a,len(sub),flush=True)
for m,(n,h) in required.items():
    if not (d/m).exists(): sp.run(['leantar','-x',saved/(m[:-6]+'.ltar')],cwd=d,check=True)
    good(d/m,h)
print('Recovered 64 packets. 106 streamed separately',flush=True)
for p in d.glob('*.olean'):
    for alt in (ram/'low',stage,ram/'root',I/'shared-counts/private-defs',I/'shared-counts/diagnostic'):
        q=alt/p.name
        if q.exists():good(q,sha(p))
print('No conflicting object shadows',flush=True)
