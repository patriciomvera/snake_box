"""Reconstruct ugraph.py's ordered DAG using disk-backed masks and exact comparisons."""
from array import array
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


def graph(p, scratch):
    with (p/"p.cnf").open() as f:
        _, _, variables, count = next(f).split()
        variables = int(variables)
        base = [0] + [mask(map(int, row.split()[:-1])) for row in f]
        assert len(base) == int(count)+1
    log = (p/"trim.log").read_text().splitlines()
    expected = int(log[1].split()[1])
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
    assert dict(roots) == dict(tuple(map(int, row.split())) for row in (p/"root_ids").read_text().splitlines())
    print(p.name, "matched", goal, len(roots), flush=True)
    return base, masks, A, B, K, vis, goal, roots
