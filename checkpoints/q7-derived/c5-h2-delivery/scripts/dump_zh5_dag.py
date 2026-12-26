import sys, os, struct, time
sys.path.insert(0, '/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/Higher-5/H5')
os.chdir('/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/Higher-5/H5')
from physical import C

t0 = time.time()
def bm(c):
    return sum(1 << (2 * abs(x) + (x < 0)) for x in set(c))

base = [0] + [bm(c) for c in C]
n_base = len(base)
D = {}
for l in open('p.lrat'):
    a = l.split()
    if a[1] == 'd': continue
    i = int(a[0]); j = a.index('0')
    D[i] = (bm(map(int, a[1:j])), list(map(int, a[j+1:-1])))
goal = i
use = {goal}
for i in reversed(D):
    if i in use: use.update(D[i][1])

even = sum(1 << (2 * i) for i in range(281))
odd = even * 2
def neg(x): return ((x & even) << 1) | ((x & odd) >> 1)

masks = base[:]
out = {i: i for i in range(n_base)}
A = [0] * n_base
B = [0] * n_base
K = [0] * n_base
cache = {c: i for i, c in enumerate(base) if i}

for i, (c, refs) in D.items():
    if i not in use: continue
    stk = []
    ass = c
    for j in refs:
        idx = out[j]; u = masks[idx]
        v = u & ~ass
        if v == 0: break
        if v & (v - 1): raise Exception((i, j))
        if neg(v) & ass: continue
        stk.append((idx, v)); ass |= neg(v)
    else:
        raise Exception(('missing', i))
    for b, p in reversed(stk):
        q = neg(p)
        if not q & u: continue
        u = (u ^ q) | (masks[b] ^ p)
        if u in cache:
            idx = cache[u]; continue
        a_n, b_n = (idx, b) if q & even else (b, idx)
        idx = len(masks); masks.append(u); cache[u] = idx
        A.append(a_n); B.append(b_n); K.append((p.bit_length() - 1) // 2)
    assert not (u & ~c)
    out[i] = idx

g_goal = out[goal]
live = {g_goal}
for i in range(len(masks) - 1, n_base - 1, -1):
    if i in live:
        live.add(A[i]); live.add(B[i])
live_sorted = sorted(live)
remap = {old: idx for idx, old in enumerate(live_sorted)}
N = len(live_sorted)
sink = remap[g_goal]

out_path = '/workspace/snake-in-the-box-q7/c5_h2_h1_work/zh5_dag.bin'
with open(out_path, 'wb') as f:
    f.write(struct.pack('<III', n_base, N, sink))
    for old in live_sorted:
        is_r = 1 if old < n_base else 0
        oid = old if is_r else 0
        a_i = remap[A[old]] if not is_r else 0
        b_i = remap[B[old]] if not is_r else 0
        k_i = K[old] if not is_r else 0
        m = masks[old]
        words = [(m >> (64 * w)) & ((1 << 64) - 1) for w in range(9)]
        f.write(struct.pack('<IIIII9Q', is_r, oid, a_i, b_i, k_i, *words))
print(f"Wrote {out_path} in {time.time()-t0:.2f}s: N={N}, sink={sink}, size={os.path.getsize(out_path)} bytes")
