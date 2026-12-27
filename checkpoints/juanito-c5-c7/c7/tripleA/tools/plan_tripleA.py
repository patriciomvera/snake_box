#!/usr/bin/env python3
"""
Deterministic variable-branching tree planner for TripleA (v22_R1_H2_R1.H1).
Projects the archived resolution DAG (tripleA_work/res.txt: 4,433 base clauses,
2,869,212 resolution steps) by branching ONLY on physical cube cell variables
v in 1..128 (slot x s = 1 + x + 64*s). ZERO SAT search.
"""
from collections import Counter
from pathlib import Path
import json, sys, time

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
MAX_STEPS = int(sys.argv[1]) if len(sys.argv) > 1 else 55000
TOP_K = int(sys.argv[2]) if len(sys.argv) > 2 else 3

t0 = time.time()
cid_to_idx = {}
is_base, base_mask, a_idx, b_idx, pivots = [], [], [], [], []
with (TA / "res.txt").open() as f:
    for line in f:
        parts = line.split()
        cid = int(parts[0])
        idx = len(is_base)
        cid_to_idx[cid] = idx
        if len(parts) == 2:
            is_base.append(True); base_mask.append(int(parts[1]))
            a_idx.append(-1); b_idx.append(-1); pivots.append(-1)
        else:
            is_base.append(False); base_mask.append(0)
            a_idx.append(cid_to_idx[int(parts[2])])
            b_idx.append(cid_to_idx[int(parts[3])])
            pivots.append(int(parts[4]))

N = len(is_base)
print(f"[plan_tripleA] Loaded {N} nodes (4433 base, {N-4433} steps) in {time.time()-t0:.2f}s", flush=True)

def restrict_dag(dag, var, val):
    ib, bm, ai, bi, pv = dag
    M = len(ib)
    rep = [0] * M
    rmask = [0] * M
    na = [0] * M
    nb = [0] * M
    for i in range(M):
        if ib[i]:
            rep[i] = i; rmask[i] = bm[i]
            continue
        k = pv[i]
        if k == var:
            r = rep[bi[i]] if val else rep[ai[i]]
            rep[i] = r; rmask[i] = rmask[r]
            continue
        ra = rep[ai[i]]; rb = rep[bi[i]]
        ma = rmask[ra]; mb = rmask[rb]
        pbit = 1 << (2 * k); nbit = 1 << (2 * k + 1)
        if not (ma & pbit):
            rep[i] = ra; rmask[i] = ma
        elif not (mb & nbit):
            rep[i] = rb; rmask[i] = mb
        else:
            rep[i] = i; na[i] = ra; nb[i] = rb
            rmask[i] = (ma ^ pbit) | (mb ^ nbit)

    root = rep[M - 1]
    seen = bytearray(M)
    stack = [root]
    seen[root] = 1
    while stack:
        u = stack.pop()
        if ib[u]: continue
        ra = na[u]; rb = nb[u]
        if not seen[ra]: seen[ra] = 1; stack.append(ra)
        if not seen[rb]: seen[rb] = 1; stack.append(rb)

    old_to_new = {}
    nib, nbm, nai, nbi, npv = [], [], [], [], []
    steps = 0; bases = 0
    for i in range(M):
        if seen[i]:
            ni = len(nib)
            old_to_new[i] = ni
            nib.append(ib[i])
            if ib[i]:
                nbm.append(bm[i]); nai.append(-1); nbi.append(-1); npv.append(-1)
                bases += 1
            else:
                nbm.append(0); nai.append(old_to_new[na[i]]); nbi.append(old_to_new[nb[i]]); npv.append(pv[i])
                steps += 1
    return (nib, nbm, nai, nbi, npv), steps, bases

root_dag = (is_base, base_mask, a_idx, b_idx, pivots)
leaves = []

def split_rec(dag, steps, bases, path):
    if steps <= MAX_STEPS:
        leaves.append({"path": path, "steps": steps, "bases": bases})
        if len(leaves) % 10 == 0 or len(leaves) <= 3:
            print(f"  leaf #{len(leaves)}: depth={len(path)}, steps={steps}, bases={bases}", flush=True)
        return {"kind": "leaf", "leaf_idx": len(leaves) - 1, "path": path, "steps": steps, "bases": bases}
    ib, _, _, _, pv = dag
    cnt = Counter(pv[i] for i in range(len(ib)) if not ib[i] and 1 <= pv[i] <= 128)
    # If small enough, only test top 2 candidates for speed
    k_try = TOP_K if steps > 200000 else 2
    cands = [v for v, _ in cnt.most_common(k_try)]
    best = None
    for v in cands:
        dT, sT, bT = restrict_dag(dag, v, True)
        dF, sF, bF = restrict_dag(dag, v, False)
        score = max(sT, sF) + 0.3 * (sT + sF)
        if best is None or score < best[0]:
            best = (score, v, dT, sT, bT, dF, sF, bF)
    _, v, dT, sT, bT, dF, sF, bF = best
    left = split_rec(dF, sF, bF, path + [[v, False]])
    right = split_rec(dT, sT, bT, path + [[v, True]])
    return {"kind": "split", "var": v, "steps": steps, "left_false": left, "right_true": right}

tree = split_rec(root_dag, N - 4433, 4433, [])
tot_steps = sum(l["steps"] for l in leaves)
summary = {
    "max_steps_target": MAX_STEPS,
    "leaves_count": len(leaves),
    "total_steps": tot_steps,
    "overhead_ratio": round(tot_steps / (N - 4433), 3),
    "min_steps": min(l["steps"] for l in leaves),
    "avg_steps": tot_steps // len(leaves),
    "max_steps": max(l["steps"] for l in leaves),
    "min_bases": min(l["bases"] for l in leaves),
    "avg_bases": sum(l["bases"] for l in leaves) // len(leaves),
    "max_bases": max(l["bases"] for l in leaves),
    "max_depth": max(len(l["path"]) for l in leaves),
    "elapsed_sec": round(time.time() - t0, 1),
}
out = {"summary": summary, "leaves": leaves, "tree": tree}
out_p = TA / "tripleA_tree_plan.json"
out_p.write_text(json.dumps(out, indent=2) + "\n")
print("[plan_tripleA] DONE:", json.dumps(summary, indent=2), flush=True)
