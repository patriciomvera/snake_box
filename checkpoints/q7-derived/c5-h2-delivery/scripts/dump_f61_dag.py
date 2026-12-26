import sys, os, struct, time
from array import array
sys.path.insert(0, '/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/F61-checked')
os.chdir('/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/F61-checked')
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
print(f"Parsed F61 LRAT in {time.time()-t0:.2f}s: {len(use)} live LRAT steps", flush=True)

even = sum(1 << (2 * i) for i in range(2731))
odd = even * 2
def neg(x): return ((x & even) << 1) | ((x & odd) >> 1)

masks = base[:]
out = {i: i for i in range(n_base)}
A = array('I', [0]) * n_base
B = array('I', [0]) * n_base
K = array('I', [0]) * n_base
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
del D, out, cache, use
n_all = len(masks)
lv = bytearray(n_all)
lv[g_goal] = 1
for i in range(n_all - 1, n_base - 1, -1):
    if lv[i]:
        lv[A[i]] = 1
        lv[B[i]] = 1
live_sorted = [i for i in range(n_all) if lv[i]]
remap = {old: idx for idx, old in enumerate(live_sorted)}
N = len(live_sorted)
sink = remap[g_goal]
n_roots = sum(1 for old in live_sorted if old < n_base)
print(f"Trimmed F61 DAG in {time.time()-t0:.2f}s: N={N} (roots={n_roots}, steps={N-n_roots})", flush=True)

# Sparse binary dump! (since F61 has 2730 vars = 5462 bits, sparse literal lists are ~15x smaller than dense 86-word bitmasks!)
out_path = '/workspace/snake-in-the-box-q7/c5_h2_h1_work/f61_dag_sparse.bin'
with open(out_path, 'wb') as f:
    f.write(struct.pack('<III', n_base, N, sink))
    for old in live_sorted:
        is_r = 1 if old < n_base else 0
        oid = old if is_r else 0
        a_i = remap[A[old]] if not is_r else 0
        b_i = remap[B[old]] if not is_r else 0
        k_i = K[old] if not is_r else 0
        m = masks[old]
        bits = []
        t = m
        while t:
            v = t & -t
            t -= v
            bits.append(v.bit_length() - 1)
        f.write(struct.pack('<IIIIII', is_r, oid, a_i, b_i, k_i, len(bits)))
        if bits:
            f.write(struct.pack(f'<{len(bits)}H', *bits))
print(f"Wrote {out_path} in {time.time()-t0:.2f}s: size={os.path.getsize(out_path)} bytes")
