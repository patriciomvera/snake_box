"""Reconcile the signed C6 parent cuts against private recover.py arrays.

Run python -B cuts6.py /private/OUT R21 R7 from the portable directory.
Writes only private indexes under OUT. Produces no Lean verdict.
"""
import hashlib
import json
import re
import sys
from pathlib import Path
import numpy as np

here = Path(__file__).resolve().parent
repo = here.parents[3]
terminal = repo / "checkpoints/q7-terminal"
out = Path(sys.argv[1]).resolve()
if not __debug__ or sys.byteorder != "little" or out.is_relative_to(repo):
    raise SystemExit("Use normal Python on little endian and private storage outside the repository")

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def reconcile(g):
    num = {"R7": "2", "R21": "3"}[g]
    cases = json.loads((terminal/"cases.json").read_text())
    parent = cases["pair6_delivery0"]
    source = cases["pair6_delivery"+num]
    assert source["inputs"] == parent["inputs"]+[parent["file"]]
    assert source["target"] == parent["target"]+".R1.H"+num
    path = terminal/source["file"]
    assert sha(path) == source["sha256"]
    text = path.read_text(encoding="utf8")
    goals = [list(map(int, re.findall(r"p(\d+)", line)))
             for line in text.splitlines() if re.search(r" := g[0-3] z w d h$", line)]
    assert len(goals) == source["subgoals"] == 4 and all(goals)
    expected = json.loads((here/"dependency-counts.json").read_text())[g]
    d = out/g/"dag"
    meta = json.loads((d/"meta.json").read_text())
    base, n, width = (meta[k] for k in ("base", "n", "width"))
    for k,h in meta["sha256"].items():
        assert sha(d/k) == h
    roots = (repo/"src/six/ExactBridges"/(g+"Roots.lean")).read_text(encoding="utf8")
    table = out/g/"root_ids"
    if not table.exists():
        table = out/g/"inputs/root_ids"
    if not table.exists():
        table = out/"R21-inputs/root_ids"
    pairs = [tuple(map(int,r.split())) for r in table.read_text().splitlines()]
    assert [m for i,m in pairs] == list(map(int,re.findall(r"Valid f (\d+)",roots)))
    m = np.memmap(d/"masks",dtype="u1",mode="r",shape=(n,width))
    assert all(int.from_bytes(m[i],"little")==v for i,v in pairs)
    a,b,p = [memoryview(np.memmap(d/f,dtype="<u4",mode="r")) for f in ("left","right","pivot")]
    tags = bytearray(n)
    for bit, targets in enumerate(goals):
        for i in targets:
            assert base<=i<n and tags[i]==0
            tags[i] = 1<<bit
    for i in range(n-1,base-1,-1):
        if tags[i]:
            assert 0<a[i]<i and 0<b[i]<i and p[i]
            tags[a[i]] |= tags[i]
            tags[b[i]] |= tags[i]
    assert hashlib.sha256(tags).hexdigest() == expected["sha256"]
    assert {i for i in range(base) if tags[i]} <= {i for i,v in pairs}
    (d/"groups").write_bytes(tags)
    # Measure every cut in the common block, without roots. Also count
    # distinct masks after removing all fixed negative literals.
    ids = np.flatnonzero(np.frombuffer(tags,dtype="u1")[base:]==15)+base
    assert len(ids)==expected["shared"]
    last = np.zeros(n,dtype="<u4")
    for side in (a,b):
        np.maximum.at(last,np.asarray(side)[ids],ids)
    outside = np.flatnonzero(np.frombuffer(tags,dtype="u1")[base:]%15)+base
    for side in (a,b):
        last[np.asarray(side)[outside]]=n
    for xs in goals:
        last[xs]=n
    assert np.all(last[ids]>ids)
    delta = np.zeros(n+1,dtype="<i4")
    delta[ids]=1
    np.subtract.at(delta,last[ids],1)
    live = np.cumsum(delta)[ids]
    peak = int(ids[live.argmax()])
    cut = ids[(ids<=peak)&(last[ids]>peak)]
    fixed = sum(2<<(2*k) for k in meta["pins"])
    distinct = {int.from_bytes(m[i],"little") & ~fixed for i in cut}
    # Conservative span that cannot be skipped by any single Store4 program:
    # 16 token positions per w leaf, at least 19 bytes per leaf even for zero words.
    window = 16*((512*1024)//19)
    left = max(0,int(live.argmax())-window)
    right = min(len(ids),left+window+1)
    result = dict(group=g, source=source["sha256"], groups=expected["sha256"],
                  derived_peak=int(live.max()), peak_index=peak, distinct=len(distinct),
                  interval=[left+1,right], min_live=int(live[left:right].min()),
                  outputs=int(live[-1]))
    print(json.dumps(result),flush=True)

for group in sys.argv[2:]:
    reconcile(group)
