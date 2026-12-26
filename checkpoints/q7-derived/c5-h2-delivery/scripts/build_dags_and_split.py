#!/usr/bin/env python3
"""
Dump verified binary-resolution DAGs (.dag.bin) and split them into <= 512 KiB leaf plans
using split_280 (W=9, nv<=280) and split_501 (W=16, nv<=501).
"""
import os, json, struct, subprocess, time
from pathlib import Path
from multiprocessing import Pool

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
IN_DIR = WORK / "h4_proofs"
DAG_DIR = WORK / "h4_dags"
DAG_DIR.mkdir(parents=True, exist_ok=True)

def bm(c):
    res = 0
    for x in set(c):
        res |= 1 << (2 * abs(x) + (1 if x < 0 else 0))
    return res

def dump_dag(name):
    t0 = time.time()
    meta = json.loads((IN_DIR / f"{name}.meta.json").read_text())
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
    W = 9 if nvars <= 280 else 16
    assert nvars <= 511, f"nvars {nvars} > 511"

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
    K = [0] * n_base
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
            A.append(a_n); B.append(b_n); K.append((p.bit_length() - 1) // 2)
        assert not (u & ~c), f"Subsume failed for {name} at {i}"
        out[i] = idx

    g_goal = out[goal]
    assert masks[g_goal] == 0
    live = {g_goal}
    for i in range(len(masks) - 1, n_base - 1, -1):
        if i in live: live.add(A[i]); live.add(B[i])
    live_sorted = sorted(live)
    remap = {old: idx for idx, old in enumerate(live_sorted)}
    N = len(live_sorted)
    sink = remap[g_goal]
    n_roots = sum(1 for old in live_sorted if old < n_base)
    n_steps = N - n_roots

    dag_path = DAG_DIR / f"{name}.dag.bin"
    fmt = f"<IIIII{W}Q"
    with open(dag_path, "wb") as f:
        f.write(struct.pack("<III", n_base, N, sink))
        for old in live_sorted:
            is_r = 1 if old < n_base else 0
            oid = old if is_r else 0
            a_i = remap[A[old]] if not is_r else 0
            b_i = remap[B[old]] if not is_r else 0
            k_i = K[old] if not is_r else 0
            m = masks[old]
            words = [(m >> (64 * w)) & ((1 << 64) - 1) for w in range(W)]
            f.write(struct.pack(fmt, is_r, oid, a_i, b_i, k_i, *words))
    dt = time.time() - t0
    return (name, nvars, W, n_roots, n_steps, dt)

def split_dag(name, W, root_id, max_steps=20000):
    splitter = str(WORK / ("split_280" if W == 9 else "split_501"))
    dag_path = str(DAG_DIR / f"{name}.dag.bin")
    plan_path = str(DAG_DIR / f"{name}.plan.txt")
    leaves_path = str(DAG_DIR / f"{name}.leaves.bin")
    t0 = time.time()
    p = subprocess.run([splitter, dag_path, plan_path, leaves_path, root_id, str(max_steps)], capture_output=True, text=True)
    assert p.returncode == 0, f"split failed for {name}: {p.stderr}"
    last_ln = [ln for ln in p.stdout.strip().splitlines() if ln.startswith("DONE!")][-1]
    print(f"SPLIT {name:26s} (W={W}): {last_ln} ({time.time()-t0:.2f}s)", flush=True)
    return last_ln

if __name__ == "__main__":
    SQ3 = [
        "square5_delivery311443", "square5_delivery311444", "square5_delivery31144144",
        "square5_delivery311441433", "square5_delivery311441434",
        "square5_delivery311441432", "square5_delivery311442",
        "square5_delivery312", "square5_delivery313", "square5_delivery314",
        "square5_delivery32", "square5_delivery33", "square5_delivery34",
    ]
    H4_S1 = [
        "H4_S1_21_26", "H4_S1_21_41", "H4_S1_31_37",
        "H4_S1_21_11", "H4_S1_31_35", "H4_S1_21_42",
    ]
    targets = SQ3 + H4_S1
    print(f"Dumping {len(targets)} DAGs across 4 workers...", flush=True)
    with Pool(4) as pool:
        dumped = pool.map(dump_dag, targets)
    for name, nv, W, nr, ns, dt in dumped:
        print(f"DAG   {name:26s}: nv={nv:3d} W={W:2d} roots={nr:4d} steps={ns:7d} ({dt:.2f}s)", flush=True)
    print("\nSplitting into <= 512 KiB leaf trees (MAX_STEPS=22000)...", flush=True)
    for name, nv, W, nr, ns, dt in dumped:
        # Use root_id = name (will map to exact OMA target during Lean emission!)
        split_dag(name, W, name, max_steps=22000)
