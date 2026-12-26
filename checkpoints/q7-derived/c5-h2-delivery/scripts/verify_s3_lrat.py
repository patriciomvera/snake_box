#!/usr/bin/env python3
"""Verify 100% RUP soundness of all 9 H4_S3_* LRAT proofs and report exact live DAG stats."""
import time, json
from pathlib import Path
from multiprocessing import Pool

IN_DIR = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/h4_proofs")

def bm(c):
    res = 0
    for x in set(c):
        res |= 1 << (2 * abs(x) + (1 if x < 0 else 0))
    return res

def verify_one(name):
    t0 = time.time()
    cnf_path = IN_DIR / f"{name}.cnf"
    lrat_path = IN_DIR / f"{name}.lrat"
    nvars = 0
    base = [0]
    with open(cnf_path) as f:
        for ln in f:
            if ln.startswith("p "): nvars = int(ln.split()[2])
            elif ln.startswith("c") or not ln.strip(): continue
            else: base.append(bm([int(x) for x in ln.split()[:-1]]))
    n_base = len(base)
    D = {}
    goal = 0
    with open(lrat_path) as f:
        for ln in f:
            a = ln.split()
            if not a or a[1] == 'd': continue
            i = int(a[0]); j = a.index('0')
            D[i] = (bm(map(int, a[1:j])), list(map(int, a[j+1:-1])))
            goal = i
    use = {goal}
    for i in reversed(list(D.keys())):
        if i in use: use.update(D[i][1])

    even = sum(1 << (2 * i) for i in range(nvars + 1))
    odd = even << 1
    def neg(x): return ((x & even) << 1) | ((x & odd) >> 1)

    masks = base[:]
    out = {i: i for i in range(n_base)}
    A = [0] * n_base
    B = [0] * n_base
    cache = {c: i for i, c in enumerate(base) if i}

    for i, (c, refs) in D.items():
        if i not in use: continue
        stk = []
        ass = c
        rem_refs = list(reversed(refs))
        confl_idx = -1
        progressed = True
        while rem_refs and confl_idx == -1 and progressed:
            progressed = False
            nxt = []
            for j in rem_refs:
                idx = out[j]; u = masks[idx]
                v = u & ~ass
                if v == 0: confl_idx = idx; break
                if (v & (v - 1)) == 0:
                    if not (neg(v) & ass): stk.append((idx, v)); ass |= neg(v)
                    progressed = True
                else: nxt.append(j)
            rem_refs = nxt
        assert confl_idx != -1, f"RUP failed for {name} at {i}"
        idx = confl_idx; u = masks[idx]
        for b, p in reversed(stk):
            q = neg(p)
            if not (q & u): continue
            u = (u ^ q) | (masks[b] ^ p)
            if u in cache: idx = cache[u]; continue
            a_n, b_n = (idx, b) if (q & even) else (b, idx)
            idx = len(masks); masks.append(u); cache[u] = idx
            A.append(a_n); B.append(b_n)
        assert not (u & ~c), f"Subsume failed for {name} at {i}"
        out[i] = idx

    g_goal = out[goal]
    assert masks[g_goal] == 0, f"Goal not empty for {name}"
    live = {g_goal}
    for i in range(len(masks) - 1, n_base - 1, -1):
        if i in live: live.add(A[i]); live.add(B[i])
    n_roots = sum(1 for old in live if old < n_base)
    n_steps = len(live) - n_roots
    return (name, nvars, n_base - 1, len(D), len(use), n_roots, n_steps, round(time.time() - t0, 2))

if __name__ == "__main__":
    S3 = [
        "H4_S3_31_55", "H4_S3_31_7", "H4_S3_31_19", "H4_S3_31_21",
        "H4_S3_21_7", "H4_S3_21_22", "H4_S3_21_25", "H4_S3_7_11", "H4_S3_7_19"
    ]
    with Pool(5) as pool:
        res = pool.map(verify_one, S3)
    for r in res:
        print(f"OK {r[0]:14s}: nv={r[1]:3d} cnf={r[2]:4d} lrat_adds={r[3]:6d} used={r[4]:6d} dag_roots={r[5]:4d} dag_steps={r[6]:8d} ({r[7]}s)")
