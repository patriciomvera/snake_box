import itertools, glob, re, os

def popcount(x): return x.bit_count()
def adj(x, y): return popcount(x ^ y) == 1
def dist(x, y): return popcount(x ^ y)

# Canonical Q6 orbit representative under B6 (xor + 6! bit permutations)
PERMS = list(itertools.permutations(range(6)))
def apply_iso(x, mask, perm):
    y = x ^ mask
    out = 0
    for i, p in enumerate(perm):
        if (y >> p) & 1:
            out |= (1 << i)
    return out

def canon(ports):
    # Anchor first element at 0 by trying each element as xor mask
    best = None
    ps = list(ports)
    for anchor in ps:
        shifted = [x ^ anchor for x in ps]
        for perm in PERMS:
            mapped = tuple(sorted(
                sum(((v >> p) & 1) << i for i, p in enumerate(perm))
                for v in shifted
            ))
            if best is None or mapped < best:
                best = mapped
    return best

def has_triangle(ports):
    # near u v iff dist(u,v) == 2
    for a, b, c in itertools.combinations(ports, 3):
        if dist(a, b) == 2 and dist(a, c) == 2 and dist(b, c) == 2:
            return True
    return False

def dist_hist(ports):
    return tuple(sorted(dist(a, b) for a, b in itertools.combinations(ports, 2)))

def parity_split(ports):
    ev = sum(1 for x in ports if popcount(x) % 2 == 0)
    od = len(ports) - ev
    return (ev, od)

def cap_check(ports):
    # Sheet capacity for jumps=5: emptyCols(true) <= 9, emptyCols(false) <= 9
    # Wait: for each parity b, each port p of parity !b has <= 2 occupied neighbors (degree <= 2)
    # Wait: in Q6, each vertex has 6 neighbors of opposite parity.
    # For a set S of ports of parity !b, the union of their neighborhoods N(S) has |N(S)| vertices of parity b.
    # Every vertex in N(S) that is OCCUPIED has at least 1 port neighbor; wait: each port p in S has <= 2 occupied neighbors!
    # So at most 2*|S| vertices in N(S) can be occupied -> at least |N(S)| - 2*|S| are EMPTY!
    # Even tighter: we can compute exact min empty in parity b by checking mult(z) = #ports in S adjacent to z.
    # sum_{z occ} mult(z) = sum_{p in S} deg_occ(p) <= 2*|S|.
    # Wait: what is the max number of occupied vertices in N(S) subject to sum_{z in Occ} mult(z) <= 2*|S|?
    # Greedy: pick vertices with smallest mult(z) >= 1 first!
    res = {}
    for b in (0, 1): # parity of columns
        S = [p for p in ports if popcount(p) % 2 != b]
        mults = sorted(sum(1 for p in S if adj(p, z)) for z in range(64) if popcount(z) % 2 == b)
        # Wait: every vertex z with mult(z) >= 1 can be occupied only if we pay mult(z) out of budget 2*|S|
        pos = [m for m in mults if m > 0]
        budget = 2 * len(S)
        occ_in_N = 0
        rem = budget
        for m in pos:
            if rem >= m:
                rem -= m
                occ_in_N += 1
        min_empty_in_N = len(pos) - occ_in_N
        res[b] = (len(S), len(pos), budget, min_empty_in_N)
    return res

# Known closed targets with FULL LRAT or ALREADY IN snake_box
KNOWN_4 = {
    "F61": [0, 12, 48, 61],
}
KNOWN_5 = {
    "ZH5": [0, 12, 31, 47, 48],
    "SQ5_21": [0, 12, 48, 60, 21],
    "SQ5_31": [0, 12, 48, 60, 31],
}

known4_c = {canon(v): k for k, v in KNOWN_4.items()}
known5_c = {canon(v): k for k, v in KNOWN_5.items()}

RESIDUALS = {
    "P1231": ([0, 12, 48, 31], [7, 19, 20, 21, 35, 36, 37, 55, 60]),
    "P1221": ([0, 12, 48, 21], [7, 11, 22, 24, 25, 26, 41, 42, 60]),
    "P127":  ([0, 12, 48, 7],  [11, 19, 20]),
}

print("=== CHECK 4-PORT SETS vs F61 ===")
for name, (base4, _) in RESIDUALS.items():
    c4 = canon(base4)
    print(f"  {name} {base4}: dist={dist_hist(base4)}, parity={parity_split(base4)}, match4={known4_c.get(c4)}, cap={cap_check(base4)}")

print("\n=== CHECK 21 RESIDUAL 5-PORT SETS ===")
orbit_groups = {}
for name, (base4, ys) in RESIDUALS.items():
    for y in ys:
        s5 = base4 + [y]
        c5 = canon(s5)
        m5 = known5_c.get(c5)
        # Also check all 4-subsets against F61!
        m4 = [sub for sub in itertools.combinations(s5, 4) if canon(sub) in known4_c]
        cap = cap_check(s5)
        tri = has_triangle(s5)
        orbit_groups.setdefault(c5, []).append(f"{name}:{y}")
        print(f"  {name} y={y:2d} {s5}: tri={tri}, parity={parity_split(s5)}, dist={dist_hist(s5)}, match5={m5}, match4={bool(m4)}, cap_minE=({cap[0][3]},{cap[1][3]})")

print(f"\n=== DISTINCT Q6 ORBITS AMONG THE 21 RESIDUALS: {len(orbit_groups)} ===")
for c5, members in sorted(orbit_groups.items(), key=lambda kv: -len(kv[1])):
    m5 = known5_c.get(c5)
    print(f"  orbit {c5} (match5={m5}): {members}")
