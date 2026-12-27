"""Run after cuts6.py. Identify mandatory dependencies of contiguous Store4 cuts.
The intervals are inclusive and one-based within the common predecessor block.
This is an audit of the existing archive order, not a Lean checker or a claim
about different proofs or different encoders.
"""
from pathlib import Path
import numpy as np
import json
import hashlib
import sys

if not __debug__ or sys.byteorder != "little":
    raise SystemExit("Use normal Python on little endian")
here = Path(__file__).resolve().parent
expected = json.loads((here/"dependency-counts.json").read_text())
for g,lo,hi in [('R21',3259976,3701480),('R7',3111842,3553346)]:
    d=Path(sys.argv[1])/g/'dag'
    s=json.loads((d/'meta.json').read_text())
    base=s['base']
    t=np.fromfile(d/'groups','u1')
    assert hashlib.sha256(t).hexdigest()==expected[g]['sha256']
    assert len(t)==s['n'] and s['group']==g
    for f in ('left','right','masks'):
        with (d/f).open("rb") as stream:
            assert hashlib.file_digest(stream,"sha256").hexdigest()==s["sha256"][f]
    ids=np.flatnonzero(t[base:]==15)+base
    # Even an all-zero leaf "(w 0x0 0x0 0x0 0x0)" costs 19 bytes
    # and holds at most 16 tokens in the published Store4 generator.
    assert hi-lo+1>16*((512*1024)//19)
    z=np.flatnonzero((t[base:]>0)&(t[base:]<15))+base
    use=np.concatenate([ids[hi:],z])
    x=np.unique(np.concatenate([np.memmap(d/f,mode='r',dtype='<u4')[use] for f in ('left','right')]))
    cut=x[(x>=base)&(x<=ids[lo-1])&(t[x]==15)]
    fixed=sum(2<<(2*k) for k in s['pins'])
    m=np.memmap(d/'masks',mode='r',dtype='u1',shape=(s['n'],s['width']))
    cs={int.from_bytes(m[i],'little')&~fixed for i in cut}
    print(g,lo,hi,len(cut),len(cs),sum(v.bit_count() for v in cs),sum(v.bit_count()<=1 for v in cs))
