#!/usr/bin/env python3
import subprocess, json, re, time
from pathlib import Path
from itertools import combinations, product
from multiprocessing import Pool

CDCL = "/workspace/snake-in-the-box-q7/c5_h2_h1_work/cdcl_rup"
OUT_DIR = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/h4_proofs")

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

def solve_sq3_compact(args):
    name, extra_units = args
    ports = [0, 12, 48, 60, 31]
    ports_set = set(ports)
    C = []
    def add(*xs): C.append(list(xs))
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
    # Odd PoolCut (4 even ports 0,12,48,60 -> al_odd = 1!)
    even_ports = [0, 12, 48, 60]
    odd_ports = [31]
    def mult_odd(z): return sum(1 for p in even_ports if adj6(p, z))
    def atom_o(x, s): return occ(x) if mult_odd(x) == 0 else [-v(x, s)]
    risk_o = []
    for x in range(64):
        if bin(x).count("1") % 2 == 1 and x not in ports_set and mult_odd(x) != 1:
            modes = [0, 1] if mult_odd(x) > 1 else [0]
            if mult_odd(x) >= 3:
                for s in modes: add(*atom_o(x, s))
            else:
                risk_o.append((x, modes))
    for (x, ms), (y, mt) in combinations(risk_o, 2):
        for s, t in product(ms, mt):
            add(*(atom_o(x, s) + atom_o(y, t)))
    # Compact Even PoolCut: bad_even <= 5 (22 even rem cols, k=5 -> 105 vars!)
    def mult_even(z): return sum(1 for p in odd_ports if adj6(p, z))
    next_var = 281
    bad_even = []
    for x in range(64):
        if bin(x).count("1") % 2 == 0 and x not in ports_set and mult_even(x) == 0:
            bx = next_var; next_var += 1
            add(v(x, 0), v(x, 1), bx)
            bad_even.append(bx)
    next_var = add_at_most_k(C, bad_even, 5, next_var)
    for u in extra_units: add(u)
    nv = next_var - 1
    cnf_path = OUT_DIR / f"{name}.cnf"
    lrat_path = OUT_DIR / f"{name}.lrat"
    meta_path = OUT_DIR / f"{name}.meta.json"
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nv} {len(C)}\n")
        for cl in C: f.write(" ".join(map(str, cl)) + " 0\n")
    t0 = time.time()
    p = subprocess.run([CDCL, str(cnf_path), str(lrat_path), "200000"], capture_output=True, text=True)
    dt = time.time() - t0
    first = p.stdout.strip().splitlines()[0] if p.stdout.strip() else "ERR"
    if p.returncode == 20:
        with open(meta_path, "w") as mf:
            json.dump({"name": name, "ports": ports, "extra_units": extra_units, "nvars": nv, "nclauses": len(C), "compact_sq3": True}, mf)
        print(f"{name:24s}: UNSAT! nv={nv} {first} ({dt:.2f}s)", flush=True)
        return (name, "UNSAT", nv)
    print(f"{name:24s}: FAIL {first} ({dt:.2f}s)", flush=True)
    return (name, "FAIL", nv)

if __name__ == "__main__":
    repo = "/workspace/snake-in-the-box-q7/git_delivery_branch"
    cases = json.load(open(f"{repo}/checkpoints/q7-terminal/cases.json"))
    jobs = []
    for child in ["square5_delivery32", "square5_delivery33", "square5_delivery34", "square5_delivery312", "square5_delivery314"]:
        parent = child[:-1]; hnum = child[-1]
        txt = open(f"{repo}/checkpoints/q7-terminal/{cases[parent]['file']}").read()
        m = re.search(rf"def H{hnum} : Prop :=([\s\S]*?)(?=\ndef |\ntheorem |\nset_option |\nend )", txt)
        units = []
        for col_s, op_s, tf_s in re.findall(r"\((\d+) : Nat\)\.testBit h\.val\) ∧ s i (=|≠) s 0\) ↔ (True|False)", m.group(1)):
            lit = v(int(col_s), 0 if op_s == "=" else 1)
            units.append(lit if tf_s == "True" else -lit)
        jobs.append((child, units))
    with Pool(4) as pool:
        pool.map(solve_sq3_compact, jobs)
