#!/usr/bin/env python3
"""
Parallel benchmark of cdcl_rup + CEGAR on:
  - All 6 slack-1 H4 cases
  - All 9 slack-3 H4 cases
  - All 13 missing children of square5_delivery3
Saves exact CNFs + LRAT proofs for every UNSAT case into /workspace/snake-in-the-box-q7/c5_h2_h1_work/h4_proofs/ !
"""
import subprocess, os, sys, time, json, re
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

def build_cnf(ports, extra_units=None, cycles=None):
    ports_set = set(ports)
    C = []
    meta = [] # ('port'|'sep'|'upper'|'lower'|'bit'|'conflict'|'pool_odd'|'pool_even'|'unit'|'cycle', info)
    def add(kind, info, *xs):
        C.append(list(xs))
        meta.append((kind, info))

    for x in range(64):
        if x in ports_set:
            for s in (0, 1): add('port', (x, s), v(x, s))
        else:
            add('sep', x, -v(x, 0), -v(x, 1))
        for s in (0, 1):
            z = v(x, s)
            nn = [x ^ (1 << i) for i in range(6)]
            for c in combinations(nn, 2 if x in ports_set else 3):
                add('upper', (x, s, list(c)), -z, *[-v(u, s) for u in c])
            for c in combinations(nn, 6 if x in ports_set else 5):
                add('lower', (x, s, list(c)), -z, *[v(u, s) for u in c], 129 + x + 64 * s)

    for x in range(128):
        col_x, sh_x = x % 64, x // 64
        for i in range(6):
            y = 257 + 12 * sh_x + 2 * i + ((col_x >> i) & 1)
            add('bit', (col_x, sh_x, i), -129 - x, y)
            if y % 2: add('conflict', (y - 257) // 2, -y, -y - 1)

    even_ports = [p for p in ports if bin(p).count("1") % 2 == 0]
    odd_ports  = [p for p in ports if bin(p).count("1") % 2 == 1]

    def add_pool_cut(kind, target_parity, helper_ports):
        def mult(z): return sum(1 for p in helper_ports if adj6(p, z))
        covered = sum(1 for x in range(64) if bin(x).count("1") % 2 == target_parity and mult(x) > 0)
        allowance = 9 + 2 * len(helper_ports) - covered
        if allowance < 0:
            add(kind, ('unsat',), )
            return allowance
        if allowance > 1:
            return allowance
        def atom(x, s):
            return occ(x) if mult(x) == 0 else [-v(x, s)]
        risk = []
        for x in range(64):
            if bin(x).count("1") % 2 == target_parity and x not in ports_set and mult(x) != 1:
                modes = [0, 1] if mult(x) > 1 else [0]
                if allowance == 0 or mult(x) >= 3:
                    for s in modes: add(kind, ('unit', x, s), *atom(x, s))
                else:
                    risk.append((x, modes))
        for (x, ms), (y, mt) in combinations(risk, 2):
            for s, t in product(ms, mt):
                add(kind, ('pair', x, s, y, t), *(atom(x, s) + atom(y, t)))
        return allowance

    al_odd  = add_pool_cut('pool_odd',  1, even_ports)
    al_even = add_pool_cut('pool_even', 0, odd_ports)

    if extra_units:
        for idx_u, u in enumerate(extra_units):
            add('extra_unit', (idx_u, u), u)

    if cycles:
        for cyc in cycles:
            add('cycle', list(cyc), *[-lit for lit in cyc])

    return C, meta, al_odd, al_even

def find_cycles_in_model(model_lits):
    true_vars = {l for l in model_lits if l > 0 and l <= 128}
    adj = {}
    for x in true_vars:
        px, sx = (x - 1) % 64, (x - 1) // 64
        nbs = []
        for b in range(6):
            y = 1 + (px ^ (1 << b)) + 64 * sx
            if y in true_vars: nbs.append(y)
        other = 1 + px + 64 * (1 - sx)
        if other in true_vars: nbs.append(other)
        adj[x] = nbs
    deg = {u: len(adj[u]) for u in true_vars}
    q = [u for u, d in deg.items() if d <= 1]
    rem = set(true_vars)
    while q:
        u = q.pop()
        if u not in rem: continue
        rem.remove(u)
        for w in adj[u]:
            if w in rem:
                deg[w] -= 1
                if deg[w] <= 1: q.append(w)
    if not rem: return []
    cycles = []
    vis = set()
    for s in sorted(rem):
        if s in vis: continue
        comp = []
        st = [s]; vis.add(s)
        while st:
            u = st.pop(); comp.append(u)
            for w in adj[u]:
                if w in rem and w not in vis:
                    vis.add(w); st.append(w)
        cycles.append(sorted(comp))
    return cycles

def solve_one(job):
    name, ports, extra_units, max_conf, max_iters = job
    t0 = time.time()
    cycles = []
    cnf_path = OUT_DIR / f"{name}.cnf"
    lrat_path = OUT_DIR / f"{name}.lrat"
    meta_path = OUT_DIR / f"{name}.meta.json"
    for it in range(max_iters):
        C, meta, al_o, al_e = build_cnf(ports, extra_units=extra_units, cycles=cycles)
        with open(cnf_path, "w") as f:
            f.write(f"p cnf 280 {len(C)}\n")
            for cl in C:
                f.write(" ".join(map(str, cl)) + " 0\n")
        p = subprocess.run([CDCL, str(cnf_path), str(lrat_path), str(max_conf)], capture_output=True, text=True)
        out = p.stdout.strip().splitlines()
        first = out[0] if out else "ERR"
        if p.returncode == 20:
            dt = time.time() - t0
            with open(meta_path, "w") as mf:
                json.dump({"name": name, "ports": ports, "extra_units": extra_units or [], "cycles": cycles, "al_odd": al_o, "al_even": al_e, "nclauses": len(C)}, mf)
            lrat_sz = lrat_path.stat().st_size if lrat_path.exists() else 0
            msg = f"{name:28s}: UNSAT! alO={al_o} alE={al_e} cyc={len(cycles):2d} {first} lrat={lrat_sz//1024}KiB ({dt:.2f}s)"
            print(msg, flush=True)
            return (name, "UNSAT", dt, lrat_sz)
        elif p.returncode == 10:
            model = []
            for ln in out[1:]:
                if ln.startswith("v "):
                    model = [int(x) for x in ln.split()[1:] if x != "0"]
            new_cycs = find_cycles_in_model(model)
            if not new_cycs:
                msg = f"{name:28s}: REAL_SAT! it={it}"
                print(msg, flush=True)
                return (name, "SAT", time.time()-t0, 0)
            cycles.extend(new_cycs)
        else:
            dt = time.time() - t0
            msg = f"{name:28s}: TIMEOUT alO={al_o} alE={al_e} cyc={len(cycles):2d} {first} ({dt:.2f}s)"
            print(msg, flush=True)
            return (name, "TIMEOUT", dt, 0)
    print(f"{name:28s}: MAX_ITERS cyc={len(cycles)}", flush=True)
    return (name, "MAX_ITERS", time.time()-t0, 0)

def parse_sq3_missing():
    repo = "/workspace/snake-in-the-box-q7/git_delivery_branch"
    with open(f"{repo}/checkpoints/q7-terminal/cases.json") as f:
        cases = json.load(f)
    missing = [
        "square5_delivery32", "square5_delivery33", "square5_delivery34",
        "square5_delivery312", "square5_delivery313", "square5_delivery314",
        "square5_delivery311442", "square5_delivery311443", "square5_delivery311444",
        "square5_delivery31144144",
        "square5_delivery311441432", "square5_delivery311441433", "square5_delivery311441434",
    ]
    jobs = []
    for child in missing:
        parent = child[:-1]
        hnum = child[-1]
        fpath = f"{repo}/checkpoints/q7-terminal/{cases[parent]['file']}"
        txt = open(fpath).read()
        m = re.search(rf"def H{hnum} : Prop :=([\s\S]*?)(?=\ndef |\ntheorem |\nset_option |\nend )", txt)
        body = m.group(1)
        # Extract all ((∃ i, q i = (fun h : Fin 6 => (X : Nat).testBit h.val) ∧ s i (=|≠) s 0) ↔ (True|False))
        units = []
        for col_s, op_s, tf_s in re.findall(r"\((\d+) : Nat\)\.testBit h\.val\) ∧ s i (=|≠) s 0\) ↔ (True|False)", body):
            col_n = int(col_s)
            sh = 0 if op_s == "=" else 1
            lit = v(col_n, sh) if tf_s == "True" else -v(col_n, sh)
            units.append(lit)
        jobs.append((child, [0, 12, 48, 60, 31], units, 150000, 30))
    return jobs

if __name__ == "__main__":
    SLACK1 = [(31,35),(31,37),(21,11),(21,26),(21,41),(21,42)]
    SLACK3 = [(31,7),(31,19),(31,21),(31,55),(21,7),(21,22),(21,25),(7,11),(7,19)]
    jobs = []
    for p1, p2 in SLACK1:
        jobs.append((f"H4_S1_{p1}_{p2}", [0,12,48,p1,p2], None, 150000, 20))
    for p1, p2 in SLACK3:
        jobs.append((f"H4_S3_{p1}_{p2}", [0,12,48,p1,p2], None, 200000, 30))
    jobs.extend(parse_sq3_missing())
    print(f"Dispatching {len(jobs)} jobs across 4 workers...", flush=True)
    with Pool(4) as pool:
        res = pool.map(solve_one, jobs)
    n_unsat = sum(1 for r in res if r[1] == "UNSAT")
    print(f"\nSUMMARY: {n_unsat}/{len(res)} UNSAT!", flush=True)
