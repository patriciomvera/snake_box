#!/usr/bin/env python3
"""
Test the 8 remaining slack-3 H4 cases with the ULTRA-COMPACT PoolCut-Even counter:
Instead of 1,563 counter variables (all 64 cols <= 17), use the exact PoolCut on EVEN columns:
  sum_{x in even} (bad(x) + costly(x)) <= 3
where bad(x) is:
  - if mult(x) == 0: hole(x)  (i.e. not slot(x,0) and not slot(x,1))
  - if mult(x) >= 2: present(x) (i.e. slot(x,0) or slot(x,1))
  - if mult(x) == 1: 0 (never bad!)
Wait: for ALL 8 slack-3 cases, |NS_even| = 10, c2 = 2, c3 = 0, |rem_even| = 19!
So there are ONLY 19 + 2 = 21 risk_even columns, and k = 3 -> ONLY 20 * 3 = 60 counter variables!!
Total variables: 280 + 21 + 60 = 361 variables (5x smaller than 1,843)!
Let's test all 8 remaining slack-3 cases right now!
"""
import subprocess, os, time, json
from pathlib import Path
from itertools import combinations, product
from multiprocessing import Pool

CDCL = "/workspace/snake-in-the-box-q7/c5_h2_h1_work/cdcl_rup"
OUT_DIR = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/h4_proofs")
OUT_DIR.mkdir(parents=True, exist_ok=True)

def v(x, s): return 1 + x + 64 * s
def occ(x): return [v(x, 0), v(x, 1)]
def adj6(x, y):
    d = x ^ y
    return d != 0 and (d & (d - 1)) == 0

def add_at_most_k(C, lits, k, next_var):
    n = len(lits)
    if k >= n: return next_var
    if k == 0:
        for l in lits: C.append([-l])
        return next_var
    s = [[0] * k for _ in range(n - 1)]
    for i in range(n - 1):
        for j in range(k):
            s[i][j] = next_var; next_var += 1
    C.append([-lits[0], s[0][0]])
    for j in range(1, k): C.append([-s[0][j]])
    for i in range(1, n - 1):
        C.append([-lits[i], s[i][0]])
        C.append([-s[i-1][0], s[i][0]])
        for j in range(1, k):
            C.append([-lits[i], -s[i-1][j-1], s[i][j]])
            C.append([-s[i-1][j], s[i][j]])
        C.append([-lits[i], -s[i-1][k-1]])
    C.append([-lits[n-1], -s[n-2][k-1]])
    return next_var

def build_cnf_s3(ports, cycles=None):
    ports_set = set(ports)
    C = []
    def add(*xs): C.append(list(xs))

    # 1. port + sep + upper + lower (vars 1..280)
    for x in range(64):
        if x in ports_set:
            for s in (0, 1): add(v(x, s))
        else:
            add(-v(x, 0), -v(x, 1))
        for s in (0, 1):
            z = v(x, s)
            nn = [x ^ (1 << i) for i in range(6)]
            for c in combinations(nn, 2 if x in ports_set else 3):
                add(-z, *[-v(u, s) for u in c])
            for c in combinations(nn, 6 if x in ports_set else 5):
                add(-z, *[v(u, s) for u in c], 129 + x + 64 * s)

    for x in range(128):
        col_x, sh_x = x % 64, x // 64
        for i in range(6):
            y = 257 + 12 * sh_x + 2 * i + ((col_x >> i) & 1)
            add(-129 - x, y)
            if y % 2: add(-y, -y - 1)

    # 2. Odd PoolCut (allowance = 1)
    even_ports = [p for p in ports if bin(p).count("1") % 2 == 0]
    odd_ports  = [p for p in ports if bin(p).count("1") % 2 == 1]
    def mult_odd(z): return sum(1 for p in even_ports if adj6(p, z))
    def atom_o(x, s): return occ(x) if mult_odd(x) == 0 else [-v(x, s)]
    risk_o = []
    for x in range(64):
        if bin(x).count("1") % 2 == 1 and x not in ports_set and mult_odd(x) != 1:
            modes = [0, 1] if mult_odd(x) > 1 else [0]
            risk_o.append((x, modes))
    for (x, ms), (y, mt) in combinations(risk_o, 2):
        for s, t in product(ms, mt):
            add(*(atom_o(x, s) + atom_o(y, t)))

    # 3. Even PoolCut (allowance = 3) via compact sequential counter!
    def mult_even(z): return sum(1 for p in odd_ports if adj6(p, z))
    next_var = 281
    bad_even_vars = []
    for x in range(64):
        if bin(x).count("1") % 2 == 0 and x not in ports_set:
            m = mult_even(x)
            if m == 0:
                bx = next_var; next_var += 1
                # if neither slot(x,0) nor slot(x,1), then bx is true
                add(v(x, 0), v(x, 1), bx)
                bad_even_vars.append(bx)
            elif m >= 2:
                bx = next_var; next_var += 1
                # if slot(x,0) or slot(x,1), then bx is true
                add(-v(x, 0), bx)
                add(-v(x, 1), bx)
                bad_even_vars.append(bx)
    covered_e = sum(1 for x in range(64) if bin(x).count("1") % 2 == 0 and mult_even(x) > 0)
    al_even = 9 + 2 * len(odd_ports) - covered_e
    next_var = add_at_most_k(C, bad_even_vars, al_even, next_var)

    # Also add combined total bad_odd + bad_even <= 3!
    # Wait: total missing = 17, sum of covered = 14 + 10 = 24, total port budget = 10 ->
    # 24 + bad_odd + bad_even <= 17 + 10 = 27 -> bad_odd + bad_even <= 3!!
    # So we can put ALL bad_odd AND bad_even together in ONE at_most_3 counter!
    # Even better: we ALREADY have bad_odd <= 1 (from pairwise clauses), and adding bad_odd + bad_even <= 3
    # is EVEN STRONGER than bad_even <= 3 alone! Let's include bad_odd vars in the SAME at_most_3 counter!
    bad_all = list(bad_even_vars)
    for x in range(64):
        if bin(x).count("1") % 2 == 1 and x not in ports_set:
            m = mult_odd(x)
            if m == 0:
                bx = next_var; next_var += 1
                add(v(x, 0), v(x, 1), bx)
                bad_all.append(bx)
            elif m >= 2:
                bx = next_var; next_var += 1
                add(-v(x, 0), bx)
                add(-v(x, 1), bx)
                bad_all.append(bx)
    # Total bad_odd + bad_even <= 3!
    next_var = add_at_most_k(C, bad_all, 3, next_var)

    if cycles:
        for cyc in cycles: add(*[-lit for lit in cyc])
    return C, next_var - 1

def solve_one(args):
    p1, p2, max_conf = args
    name = f"H4_S3_{p1}_{p2}"
    t0 = time.time()
    cnf_path = OUT_DIR / f"{name}.cnf"
    lrat_path = OUT_DIR / f"{name}.lrat"
    meta_path = OUT_DIR / f"{name}.meta.json"
    C, nv = build_cnf_s3([0, 12, 48, p1, p2])
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nv} {len(C)}\n")
        for cl in C: f.write(" ".join(map(str, cl)) + " 0\n")
    p = subprocess.run([CDCL, str(cnf_path), str(lrat_path), str(max_conf)], capture_output=True, text=True)
    out = p.stdout.strip().splitlines()
    first = out[0] if out else "ERR"
    dt = time.time() - t0
    if p.returncode == 20:
        with open(meta_path, "w") as mf:
            json.dump({"name": name, "ports": [0,12,48,p1,p2], "nvars": nv, "nclauses": len(C), "compact_s3": True}, mf)
        lrat_sz = lrat_path.stat().st_size if lrat_path.exists() else 0
        print(f"{name:20s}: UNSAT! nv={nv} {first} lrat={lrat_sz//1024}KiB ({dt:.2f}s)", flush=True)
        return (name, "UNSAT")
    else:
        print(f"{name:20s}: {first} nv={nv} ({dt:.2f}s)", flush=True)
        return (name, first.split()[0])

if __name__ == "__main__":
    SLACK3_REM = [(31,7),(31,19),(31,21),(21,7),(21,22),(21,25),(7,11),(7,19)]
    with Pool(4) as pool:
        res = pool.map(solve_one, [(p1, p2, 200000) for p1, p2 in SLACK3_REM])
    print("SUMMARY:", sum(1 for r in res if r[1]=="UNSAT"), "/", len(res), "UNSAT")
