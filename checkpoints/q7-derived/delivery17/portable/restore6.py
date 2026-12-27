"""Restore C6 from hash-checked regenerated archives, without the original ZIP and trim.log.
From portable/, put exactR7.cnf and exactR7.lrat as OUT/R7/p.cnf and OUT/R7/p.lrat.
Do the same for R21. Use a fresh private OUT outside the repository with 11 GiB free.
python -B restore6.py OUT R21 R7
python -B cuts6.py OUT R21 R7
This replays historical data only. No solver, no Lean verdict.
"""
from array import array
import json, sys, re
from six import encode
from pathlib import Path
from tempfile import TemporaryFile
from mmap import mmap
import hashlib


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def mask(lits):
    return sum(1 << (2*abs(x)+(x < 0)) for x in set(lits))


class Masks:
    def __init__(self, n, width, scratch):
        self.file = TemporaryFile(dir=scratch)
        self.width = width
        self.file.truncate(n*width)
        self.data = mmap(self.file.fileno(), n*width)
        self.n = 0

    def __getitem__(self, i):
        assert 0 <= i < self.n
        return int.from_bytes(self.data[i*self.width:(i+1)*self.width], "little")

    def __setitem__(self, i, m):
        assert 0 <= i < self.n
        self.data[i*self.width:(i+1)*self.width] = m.to_bytes(self.width, "little")

    def append(self, m):
        self.n += 1
        self[self.n-1] = m

    def close(self):
        self.data.close()
        self.file.close()


def graph(p, scratch, group):
    with (p/"p.cnf").open() as f:
        _, _, variables, count = next(f).split()
        variables = int(variables)
        base = [0] + [mask(map(int, row.split()[:-1])) for row in f]
        assert len(base) == int(count)+1
    stats = json.loads((here/(group+".json")).read_text())
    expected = stats["goal"]
    source = repo/"src/six/ExactBridges"/(group+"Roots.lean")
    assert sha(source) == pins[group][3]
    assert sha(p/"p.cnf") == pins[group][0] and sha(p/"p.lrat") == pins[group][1]
    ids, offsets, refs = array("I"), array("I", [0]), array("I")
    targets = []
    with (p/"p.lrat").open("rb") as f:
        for row in f:
            fields = row.split()
            if fields[1] == b"d":
                continue
            h = fields.index(b"0")
            ids.append(int(fields[0]))
            targets.append(mask(map(int, fields[1:h])))
            refs.extend(map(int, fields[h+1:-1]))
            offsets.append(len(refs))
    use = {ids[-1]}
    for j in reversed(range(len(ids))):
        if ids[j] in use:
            use.update(refs[offsets[j]:offsets[j+1]])
    print(p.name, "reachable LRAT", len(use), flush=True)
    masks = Masks(expected+1, (variables*2+9)//8, scratch)
    A, B, K = (array("I", [0])*len(base) for _ in range(3))
    slots = (expected*2).bit_length()
    cache = array("Q", [0]) * (1 << slots)
    def locate(m):
        # Fold the high bits too. Hash hits always compare the complete clause.
        key = hash(m.to_bytes(masks.width, "little")) & ((1 << 64)-1)
        tag = key >> 32
        h = key & (len(cache)-1)
        while (word := cache[h]):
            i = word & 0xffffffff
            if word >> 32 == tag and masks[i] == m:
                return h, tag, i
            h = (h+1) & (len(cache)-1)
        return h, tag, 0
    for i, m in enumerate(base):
        masks.append(m)
        if i:
            h, tag, _ = locate(m)
            cache[h] = (tag << 32) | i
    out = dict(enumerate(range(len(base))))
    even = sum(1 << (2*i) for i in range(variables+1))
    for j, target in enumerate(targets):
        if ids[j] not in use:
            continue
        stack, ass = [], target
        for r in refs[offsets[j]:offsets[j+1]]:
            idx = out[r]
            u = masks[idx]
            v = u & ~ass
            if not v:
                break
            assert v.bit_count() == 1
            q = v << 1 if v & even else v >> 1
            if not q & ass:
                stack.append((idx, v, q))
                ass |= q
        else:
            raise ValueError(ids[j])
        for b, v, q in reversed(stack):
            if not q & u:
                continue
            u = (u ^ q) | (masks[b] ^ v)
            h, tag, old = locate(u)
            if old:
                idx = old
                continue
            a, b = (idx, b) if q & even else (b, idx)
            idx = len(A)
            masks.append(u)
            cache[h] = (tag << 32) | idx
            A.append(a)
            B.append(b)
            K.append((v.bit_length()-1)//2)
        assert not u & ~target
        out[ids[j]] = idx
    goal = out[ids[-1]]
    assert goal == expected == len(A)-1 and masks[goal] == 0
    vis = bytearray(len(A))
    vis[goal] = 1
    for i in reversed(range(len(base), len(A))):
        if vis[i]:
            vis[A[i]] = vis[B[i]] = 1
    roots = [(i, m) for i, m in enumerate(base) if vis[i]]
    data = "".join(f"{i} {m}\n" for i,m in roots).encode()
    assert len(roots)==stats["roots"]
    assert hashlib.sha256(data).hexdigest()==pins[group][2]
    assert [m for i,m in roots]==list(map(int,re.findall(r"Valid f (\d+)",source.read_text())))
    if (p/"root_ids").exists():
        assert (p/"root_ids").read_bytes()==data
    else:
        (p/"root_ids").write_bytes(data)
    assert dict(roots) == dict(tuple(map(int, row.split())) for row in (p/"root_ids").read_text().splitlines())
    print(p.name, "matched", goal, len(roots), flush=True)
    return base, masks, A, B, K, vis, goal, roots

here = Path(__file__).resolve().parent
repo = here.parents[3]
bank = here.parent/"boundaries-six"
pins = {
    "R7": ("b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5",
           "ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c",
           "0ad3b0bb0c53d954384104e5a48724936c4fbeabe170ab6dd4a7f1d98a3e9479",
           "9458f7e0eaeed6c96b563237d5bc83a5de6915b289f98c2d77773f0701f095f1"),
    "R21": ("9acab414dc84257b2dd05387e2055fff0763e8468bb1d0f16657e0961ac68a62",
            "c8ae80fd718fab5a4f491f61fc8ea2fa4bf3caf7804e58d61001a7242488c91a",
            "63d2d23c06cc9f32836254fe92b9f876f230f3832b17525a21122aeeafdfb5f6",
            "19f6f2187f4064ec6cb5f510424fde045939ab5fab5d1d74a65b03cbec696261")
}

def recover(group, out):
    d = out/group
    p = d
    spec=json.loads((bank/(group+".boundary.json")).read_text())
    base, masks, A, B, K, visible, goal, roots = graph(p,d,group)
    n=len(A)
    start=len(base)
    bits={x+off for x in [0,12,48,int(group[1:])] for off in (1,65,193)}
    alias=array("I",range(n))
    for i in range(start,n):
        if not visible[i]:
            continue
        a,b,k=alias[A[i]],alias[B[i]],K[i]
        A[i],B[i]=a,b
        u,v=masks[a],masks[b]
        if k in bits:
            r=b
        elif not u & (1<<(2*k)):
            r=a
        elif not v & (2<<(2*k)):
            r=b
        else:
            masks[i]=(u^(1<<(2*k))) | (v^(2<<(2*k)))
            continue
        # The restricted node copies its surviving parent. Do not merge merely similar clauses.
        masks[i]=masks[r]
        assert r<i and masks[i]==masks[r]
        alias[i]=r
    stop=alias[goal]
    assert not masks[stop] & ~sum(2<<(2*k) for k in bits)
    last=array("I",[0])*n
    last[stop]=n
    for i in reversed(range(start,n)):
        if last[i]:
            assert alias[i]==i
            for x in A[i],B[i]:
                if not last[x]:
                    last[x]=i
    print(group,"restricted goal",stop,flush=True)
    work=d/"dag"
    work.mkdir(exist_ok=True)
    for name,values in (("left",A),("right",B),("pivot",K),("last",last),("alias",alias)):
        with (work/name).open("wb") as f:
            values.tofile(f)
    with (work/"masks").open("wb") as f:
        for offset in range(0,n*masks.width,1<<23):
            f.write(masks.data[offset:offset+(1<<23)])
    meta=dict(group=group,base=start,n=n,width=masks.width,goal=stop,
              pins=sorted(bits),roots=sum(bool(v) for v in last[:start]))
    live={}
    cuts=[]
    step=0
    total=1
    peak=0
    best={}
    ref={r["step"] for r in spec["frontiers"]}
    for i in range(start,n):
        if not last[i]:
            continue
        step+=1
        for x in A[i],B[i]:
            if x>=start and last[x]==i and x in live:
                total-=live.pop(x)
        size=len(encode(masks[i]))+1
        live[i]=size
        total+=size
        peak=max(total,peak)
        if step in ref:
            cuts.append([step,len(live),total])
        if step<=512 or step%24576==0:
            if step in (32,64,128,256,512) or step%983040==0:
                print(group,step,len(live),total,flush=True)
        if total<=1700:
            best[step//24576]=[step,i,len(live),total]
    assert step==spec["resolutions"] and len(live)==1 and stop in live
    masks.close()
    meta.update(steps=step,peak=peak,first=cuts[0],last=cuts[-1],small=list(best.values()))
    (work/"cuts.json").write_text(json.dumps(cuts))
    meta["sha256"]={name:sha(work/name) for name in ("left","right","pivot","last","alias","masks","cuts.json")}
    (work/"meta.json").write_bytes((json.dumps(meta,indent=2)+"\n").encode())
    print(group,"small",len(best),list(best.values())[:3],flush=True)


if __name__=="__main__":
    out = Path(sys.argv[1]).resolve()
    if not __debug__ or sys.byteorder!="little" or array("I").itemsize!=4 or out.is_relative_to(repo):
        raise SystemExit("Use normal Python on little endian and private storage outside the repository")
    for group in sys.argv[2:]:
        assert group in pins and not (out/group/"dag").exists()
        recover(group,out)
