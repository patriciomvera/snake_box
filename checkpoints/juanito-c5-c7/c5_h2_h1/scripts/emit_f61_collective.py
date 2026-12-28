#!/usr/bin/env python3
"""
Emit 26b4f6bc-compliant Store4 + ReplayFast collective (and single-leaf) proofs for F61.
ZERO SAT search — replays archived f61_leaves.bin + F61-checked physical.py verbatim.
"""
import argparse, hashlib, itertools as it, json, os, struct, sys, time
from collections import defaultdict
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
MAP_PATH = COL / "f61" / "f61_4way_map.json"
LEAVES_BIN = WORK / "f61_leaves.bin"
LEAF_REF = Path("/workspace/snake-in-the-box-q7/c5_recon/term/leaf24432.lean")
TRIPLEA_PREAMBLE = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/tripleA_preamble.lean")

EVEN5462 = (1 << 5462) // 3
EVEN_MASK_N = 43  # 43 * 64 = 2752 vars = 5504 bits >= 5462
EVEN_MASK_VAL = (1 << (128 * EVEN_MASK_N)) // 3
SNODE_FMT = "<IIIIIIH6xQ"
SNODE_SZ = struct.calcsize(SNODE_FMT)
assert SNODE_SZ == 40


def build_header_and_proofs():
    sys.path.insert(0, str(WORK / "unpacked" / "F61-checked"))
    old_cwd = os.getcwd()
    os.chdir(WORK / "unpacked" / "F61-checked")
    from physical import C
    os.chdir(old_cwd)

    leaf_ref_lines = LEAF_REF.read_text().splitlines()
    f61_base = "\n".join(leaf_ref_lines[2:2165])
    f61_base = f61_base.replace("((2^7130-1)/3)", "((2^5462-1)/3)")

    # Extract ReplayFast verbatim from tripleA_preamble.lean
    tp_lines = TRIPLEA_PREAMBLE.read_text().splitlines()
    i0 = next(i for i, l in enumerate(tp_lines) if l.strip() == "namespace ReplayFast")
    i1 = next(i for i in range(i0 + 1, len(tp_lines)) if tp_lines[i].strip() == "end ReplayFast")
    replay_fast = "\n".join(tp_lines[i0 : i1 + 1])

    exact_last_block = """
namespace Q7.FiveReach
open Wedge CertFive

set_option maxHeartbeats 3000000 in
theorem lastC {p : Path} {d t r : List Nat} (h : Physical d t p) (sub : r ⊆ d)
    (size : r.length = 4) (l : List Nat)
    (ok : ∀ x : Fin 64, x.val ∉ r → (∀ y ∈ r, adjacent x.val y = false) → x.val ∈ l) :
    Valid (total t p d) (lits (fun x => pos (D x)) l) := by
  have e : ∃ x ∈ d, x ∉ r := by
    apply Classical.byContradiction; intro no
    have s : d ⊆ r := fun x a => Classical.byContradiction fun n => no ⟨x, a, n⟩
    have := List.Nodup.length_le_of_subset h.sh.distinct s
    have := h.sh.size
    omega
  obtain ⟨x, a, n⟩ := e
  obtain ⟨i, j, ij, ci, cj, dif⟩ := (h.sh.ports x).mp a
  have b : x < 64 := ci ▸ col_lt p i
  have nonadj : ∀ y ∈ r, adjacent x y = false := by
    intro y hy
    cases ha : adjacent x y
    · rfl
    · exfalso
      obtain ⟨u, v, uv, cu, cv, dif2⟩ := (h.sh.ports y).mp (sub hy)
      have xy : x ≠ y := by intro eq; subst eq; rw [adjacent, Nat.xor_self] at ha; contradiction
      have ne_ju : j ≠ u := fun eq => xy (cj.symm.trans (eq ▸ cu))
      have ne_iv : i ≠ v := fun eq => xy (ci.symm.trans (eq ▸ cv))
      have ne_iu : i ≠ u := fun eq => xy (ci.symm.trans (eq ▸ cu))
      have ne_jv : j ≠ v := fun eq => xy (cj.symm.trans (eq ▸ cv))
      unfold col at ci cj cu cv
      have a1 : wordAdj (p i).2 (p u).2 := (adj_pack _ _).mp (by rw [ci, cu]; exact ha)
      have a2 : wordAdj (p j).2 (p v).2 := (adj_pack _ _).mp (by rw [cj, cv]; exact ha)
      have a3 : wordAdj (p i).2 (p v).2 := (adj_pack _ _).mp (by rw [ci, cv]; exact ha)
      have a4 : wordAdj (p j).2 (p u).2 := (adj_pack _ _).mp (by rw [cj, cu]; exact ha)
      cases hsi : (p i).1 <;> cases hsj : (p j).1 <;> cases hsu : (p u).1 <;> cases hsv : (p v).1 <;>
        simp_all only [ne_eq, not_true_eq_false]
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
  have mem := ok ⟨x, b⟩ n nonadj
  exact anyOk (g:=fun z => pos (D z)) mem (posOk ((delta _ b).mpr a))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem exactLast {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,61] ⊆ d) :
    Valid (total t p d) 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by
  have a := lastC h sub rfl [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] (by decide +kernel)
  have eq : lits (fun x => pos (D x)) [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] = 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by decide +kernel
  rw [eq] at a
  exact a
end Q7.FiveReach
"""

    header = f61_base + "\n" + replay_fast + "\n" + exact_last_block

    root_ports = [0, 12, 48, 61]
    PROOFS = []
    def add(s): PROOFS.append("(" + s + ")")
    dec = " (by decide)"
    hv = "h hv1 hv2"
    for x in root_ports:
        for s in [0, 1]: add(f"portPin h {x} {s} (sub (by decide))" + dec)
    for i in range(128):
        a = i + 1; ns = [(i ^ (1 << j)) + 1 for j in range(7)]
        for t in it.combinations(ns, 3): add(f"up {hv} {a} {list(t)}" + dec)
        for j in ns: add(f"low {hv} {a} {[u for u in ns if u != j]}" + dec)
        for j, l in it.combinations(range(7), 2):
            if i & ((1 << j) | (1 << l)) == 0:
                add(f"cycle {hv} {[a, ns[j], ns[l], 1 + (i ^ (1 << j) ^ (1 << l))]}" + dec)
        for j in range(6):
            y = 257 + 12 * (i // 64) + 2 * j + ((i >> j) & 1)
            add(f"bitC {hv} {i % 64} {i // 64} {j}" + dec)
            if y % 2: add(f"conC {hv} {(y - 257) // 2}" + dec)
    possible = [x for x in range(64) if x not in root_ports and all((x ^ r).bit_count() != 1 for r in root_ports)]
    add("exactLast h sub")
    for x in possible:
        for s in [0, 1]: add(f"dblC h {x} {s}" + dec)
    for x, y in it.combinations([x for x in range(64) if x not in root_ports], 2):
        add(f"uniqueC h sub rfl (by decide) {x} {y}" + dec)
    def mul(x): return sum((x ^ r).bit_count() == 1 for r in root_ports[:3])
    def reg(x): return [0] if mul(x) == 0 else [0, 1]
    R = [x for x in range(64) if x.bit_count() % 2 and mul(x) != 1]
    for x, y in it.combinations(R, 2):
        for u in reg(x):
            for v in reg(y): add(f"jointC h {x} {u} {y} {v}" + dec)
    for x in R:
        for y in range(128):
            if (y % 64).bit_count() % 2:
                for u in reg(x): add(f"endpointC h {x} {u} {y % 64} {y // 64}" + dec)
    ct = "ct0"
    for x in range(64):
        add(f"missingC h {x}" + dec)
        for j in range(1, 19):
            add(f"stayC {ct} {x} {j}" + dec * 2)
            add((f"incC {ct} {x} {j}" if j > 1 else f"firstC {ct} {x}") + dec)
    add(f"capC h.sh {ct}")
    for i in range(128):
        for x, z in it.combinations([1 + (i ^ (1 << j)) for j in range(7)], 2):
            for s in ["false", "true"]: add(f"phaseTotal h.ord t d {x} {i + 1} {z} (by decide) {s}")
    for mod in (3, 5):
        lb = "l3" if mod == 3 else "l5"
        for x in range(1, 129):
            add(f"chooseC (x:={x}) _ _ {lb}" + dec * 2)
            nn = [1 + ((x - 1) ^ (1 << j)) for j in range(7)]
            for y in nn:
                if x < y:
                    for i, j in it.product(range(mod), repeat=2):
                        if (i - j) % mod not in [1, mod - 1]:
                            add(f"adjacentC (x:={x}) (y:={y}) (i:={i}) (j:={j}) _ _ {lb} h.ord (by unfold touches; decide)" + dec * 2 + " (by unfold consecutive; decide)")
            for y, z in it.combinations(nn, 2):
                for i in range(mod):
                    add(f"differentC (x:={y}) (y:={x}) (z:={z}) (i:={i}) _ _ {lb} h.ord" + dec * 3)
    assert len(PROOFS) == len(C), f"{len(PROOFS)} != {len(C)}"
    return header, PROOFS


def rf_res(x: int, y: int) -> int:
    m = (x & (y >> 1)) & EVEN_MASK_VAL
    if m:
        p = m ^ (m & (m - 1))
        return (x ^ p) | (y ^ (p * 2))
    m2 = ((x >> 1) & y) & EVEN_MASK_VAL
    if m2:
        p = m2 ^ (m2 & (m2 - 1))
        return (y ^ p) | (x ^ (p * 2))
    return x | y


def encode_readbits_list(bits):
    assert len(bits) <= 40, f"too many bits in root clause: {len(bits)}"
    return sum(b << (13 * k) for k, b in enumerate(bits))


def encode_packed_prog(toks: list[int], max_depth: int = 6) -> tuple[str, int]:
    words = []
    for i in range(0, len(toks), 4):
        w = 0
        for j in range(4):
            t = toks[i + j] if i + j < len(toks) else 0
            w |= (t & 32767) << (15 * j)
        words.append(w)
    while len(words) % 4 != 0:
        words.append(0)
    if not words:
        words = [0, 0, 0, 0]

    g_size = 4 << max_depth
    groups = []
    i = 0
    while i < len(words):
        rem = len(words) - i
        d = max_depth
        while d > 0 and (4 << d) > rem:
            d -= 1
        sz = 4 << d
        val = 0
        for k, w in enumerate(words[i : i + sz]):
            val |= w << (60 * k)
        groups.append(f"(ReplayFast.packedGroup {d} 0x{val:x})")
        i += sz

    def fold_seq(xs):
        if len(xs) == 1:
            return xs[0]
        m = len(xs) // 2
        return f"(q {fold_seq(xs[:m])} {fold_seq(xs[m:])})"

    return fold_seq(groups), len(words)


def build_balanced_store(items):
    """items: list of (oid, bits, mask). Assigns binary-interleaved slots 0..U-1?
    Wait: Replay.get s i uses i%2, i/2! So slot index for node in binary tree MUST match Replay.get!"""
    # Actually we assign slot indices by the exact binary tree structure of items!
    def rec(xs, i=0, k=1):
        if len(xs) == 1:
            return ("tip", xs[0], i)
        j = len(xs) // 2
        return ("fork", rec(xs[:j], i, k * 2), rec(xs[j:], i + k, k * 2))
    return rec(items)


def collect_slot_map(tree):
    out = {}
    def walk(node):
        if node[0] == "tip":
            out[node[1][0]] = (node[2], node[1][2])  # oid -> (slot, mask)
        else:
            walk(node[1]); walk(node[2])
    walk(tree)
    return out


def store_expr_str(node):
    if node[0] == "tip":
        return f"(leaf {encode_readbits_list(node[1][1])})"
    return f"(.fork {store_expr_str(node[1])} {store_expr_str(node[2])})"


def proof_tree_str(node, PROOFS):
    if node[0] == "tip":
        return PROOFS[node[1][0] - 1]
    return f"⟨{proof_tree_str(node[1], PROOFS)},{proof_tree_str(node[2], PROOFS)}⟩"


def load_leaves_from_bin(wanted_old_ids: set[str]):
    loaded = {}
    with open(LEAVES_BIN, "rb") as fp:
        while len(loaded) < len(wanted_old_ids):
            hdr = fp.read(4)
            if not hdr:
                break
            id_len = struct.unpack("<I", hdr)[0]
            nid = fp.read(id_len).decode()
            dp = struct.unpack("<I", fp.read(4))[0]
            path = [struct.unpack("<ii", fp.read(8)) for _ in range(dp)]
            n_nodes, sink, lit_len = struct.unpack("<III", fp.read(12))
            if nid in wanted_old_ids:
                raw_nodes = fp.read(n_nodes * SNODE_SZ)
                raw_lits = fp.read(lit_len * 2)
                loaded[nid] = (path, n_nodes, sink, raw_nodes, raw_lits)
            else:
                fp.seek(n_nodes * SNODE_SZ + lit_len * 2, 1)
    assert len(loaded) == len(wanted_old_ids), f"Missing leaves: {wanted_old_ids - set(loaded)}"
    return loaded


def compile_union_leaves(leaf_blobs: list[tuple[str, list[tuple[int, int]], int, int, bytes, bytes]]):
    """Compile 1 or more leaves into ONE Store4 + ReplayFast union program."""
    union_roots = {}  # oid -> (bits, mask)
    canon_to_id = {}
    node_map = {}
    topo_keys = []
    branches = []

    for old_id, path, n_nodes, sink, raw_nodes, raw_lits in leaf_blobs:
        all_lits = struct.unpack(f"<{len(raw_lits)//2}H", raw_lits) if raw_lits else ()
        local_key = {}
        masks = [0] * n_nodes
        for idx in range(n_nodes):
            is_r, oid, a, b, k, off, ln, _ = struct.unpack_from(SNODE_FMT, raw_nodes, idx * SNODE_SZ)
            bits = all_lits[off : off + ln]
            m = 0
            for bt in bits:
                m |= (1 << bt)
            masks[idx] = m
            if is_r:
                if oid not in union_roots:
                    union_roots[oid] = (bits, m)
                else:
                    assert union_roots[oid][1] == m
                local_key[idx] = ("B", oid)
            else:
                ka = local_key[a]
                kb = local_key[b]
                sig = (m, ka, kb) if ka <= kb else (m, kb, ka)
                sid = canon_to_id.get(sig)
                if sid is None:
                    sid = len(topo_keys)
                    canon_to_id[sig] = sid
                    key = ("S", sid)
                    node_map[key] = (ka, kb, m)
                    topo_keys.append(key)
                else:
                    key = ("S", sid)
                local_key[idx] = key
        branches.append({
            "old_id": old_id,
            "path": path,
            "root_key": local_key[sink],
            "target_val": masks[sink],
        })

    items = [(oid, union_roots[oid][0], union_roots[oid][1]) for oid in sorted(union_roots)]
    s0_tree = build_balanced_store(items)
    slot_map = collect_slot_map(s0_tree)  # oid -> (slot, mask)
    max_base_slot = max(sl for sl, _ in slot_map.values())
    U = len(items)
    base_to_slot = {("B", oid): sl for oid, (sl, _) in slot_map.items()}
    sim_store = {sl: m for sl, m in slot_map.values()}
    # Fill any gaps in 0..max_base_slot? Replay.get wraps around, so start dynamic slots at max_base_slot + 1!
    nxt = max_base_slot + 1
    free_s = []
    max_sl = nxt

    target_root_keys = {b["root_key"] for b in branches}
    use_cnt = defaultdict(int)
    last_use = {}
    for step_i, k in enumerate(topo_keys):
        ka, kb, _ = node_map[k]
        use_cnt[ka] += 1
        use_cnt[kb] += 1
        last_use[ka] = step_i
        last_use[kb] = step_i

    id_to_slot = dict(base_to_slot)
    # Initial accumulator is get4 s0_4 0
    slot0_oid = next(oid for oid, (sl, _) in slot_map.items() if sl == 0)
    cur_acc_key = ("B", slot0_oid)
    sim_acc = sim_store[0]
    toks = []

    for step_i, k in enumerate(topo_keys):
        ka, kb, vc = node_map[k]
        if ka == cur_acc_key and kb in id_to_slot:
            sb = id_to_slot[kb]
            toks.append((sb << 2) | 2)
            sim_acc = rf_res(sim_acc, sim_store[sb])
        elif kb == cur_acc_key and ka in id_to_slot:
            sa = id_to_slot[ka]
            toks.append((sa << 2) | 2)
            sim_acc = rf_res(sim_acc, sim_store[sa])
        else:
            sa, sb = id_to_slot[ka], id_to_slot[kb]
            toks.append((sa << 2) | 1)
            toks.append((sb << 2) | 2)
            sim_acc = rf_res(sim_store[sa], sim_store[sb])
        assert sim_acc == vc, f"rf_res mismatch at step {step_i}"
        cur_acc_key = k

        for mx in (ka, kb):
            if mx not in base_to_slot and mx not in target_root_keys:
                if last_use.get(mx, -1) == step_i and mx in id_to_slot:
                    free_s.append(id_to_slot.pop(mx))

        need_put = (k in target_root_keys) or (use_cnt.get(k, 0) > 1)
        if not need_put and step_i + 1 < len(topo_keys):
            nka, nkb, _ = node_map[topo_keys[step_i + 1]]
            if nka != k and nkb != k:
                need_put = True
        if need_put:
            dst = free_s.pop() if free_s else nxt
            if dst == nxt:
                nxt += 1
            if nxt > max_sl:
                max_sl = nxt
            id_to_slot[k] = dst
            sim_store[dst] = sim_acc
            toks.append((dst << 2) | 3)

    for b in branches:
        sl = id_to_slot[b["root_key"]]
        assert sim_store[sl] == b["target_val"]
        b["out_slot"] = sl

    depth = 6 if max_sl <= 4096 else 7
    prog_expr, nw = encode_packed_prog(toks, max_depth=6)
    return {
        "s0_tree": s0_tree,
        "union_bases": U,
        "union_steps": len(topo_keys),
        "max_slot": max_sl,
        "depth": depth,
        "packed_words": nw,
        "token_count": len(toks),
        "prog_expr": prog_expr,
        "branches": branches,
    }


def make_peel_lines(path: list[tuple[int, int]], final_mask: int, indent: str = "  ") -> list[str]:
    if final_mask == 0:
        return [f"{indent}exact Replay.refute hsat"]
    path_map = {var: (idx_p, val) for idx_p, (var, val) in enumerate(path)}
    final_bits = []
    t = final_mask
    while t:
        v = t & -t; t -= v
        bit = v.bit_length() - 1
        var = bit // 2; is_neg = (bit % 2 == 1)
        idx_p, val = path_map[var]
        assert (is_neg and val == 1) or ((not is_neg) and val == 0)
        final_bits.append((bit, var, val, idx_p))

    top_bit = final_mask.bit_length()
    disj = " ∨ ".join(f"z.val={bit}" for bit, _, _, _ in final_bits)
    cases_pat = "|".join("rfl" for _ in final_bits)
    lines = []
    for _, var, val, idx_p in final_bits:
        col = (var - 1) % 64
        lay = (var - 1) // 64
        if val == 1:
            lines.append(
                f"{indent}have b{var} : total t p u {var} = true := by\n"
                f"{indent}  rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]\n"
                f"{indent}  change assign p (slot {col} {lay}) = true\n"
                f"{indent}  rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]\n"
                f"{indent}  obtain ⟨i, hq, hs⟩ := j{idx_p}\n"
                f"{indent}  exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩"
            )
        else:
            lines.append(
                f"{indent}have b{var} : total t p u {var} = false := by\n"
                f"{indent}  rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]\n"
                f"{indent}  change ¬(assign p (slot {col} {lay}) = true)\n"
                f"{indent}  rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]\n"
                f"{indent}  rintro ⟨i, hq, hl⟩\n"
                f"{indent}  apply j{idx_p}\n"
                f"{indent}  exact ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩"
            )
    b_simp = ",".join(f"b{var}" for _, var, _, _ in final_bits)
    lines.append(
        f"{indent}obtain ⟨i, hit, ok⟩ := hsat\n"
        f"{indent}have lo : i < {top_bit} := by\n"
        f"{indent}  by_contra! h\n"
        f"{indent}  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 0x{final_mask:x} < 2^{top_bit} by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit\n"
        f"{indent}  contradiction\n"
        f"{indent}have c := (show ∀ z : Fin {top_bit}, (0x{final_mask:x} : Nat).testBit z.val → {disj} by decide +kernel) ⟨i, lo⟩ hit\n"
        f"{indent}rcases c with {cases_pat} <;> simp [{b_simp}] at ok"
    )
    return lines


def emit_single_leaf_source(target: str, leaf_blob, header: str, PROOFS: list[str]) -> tuple[str, dict]:
    comp = compile_union_leaves([leaf_blob])
    assert comp["max_slot"] <= 8192, f"max_slot {comp['max_slot']} > 8192"
    b0 = comp["branches"][0]
    sl0, tv0 = b0["out_slot"], b0["target_val"]
    path = b0["path"]
    parent_stem, h_idx = target.rsplit(".H", 1)
    parent_mod = "R_" + parent_stem.replace(".", "_")

    b_theorems = []
    def emit_link_node(node, tag, d):
        if d == 0 or node[0] != "fork":
            s_name = f"st{tag}"
            th_name = f"b{tag}"
            b_theorems.append(f"private def {s_name} : Replay.Store := {store_expr_str(node)}")
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\n"
                f"set_option maxHeartbeats 90000000 in\n"
                f"private theorem {th_name} {{p : Wedge.Path}} {{d t}} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) : "
                f"Replay.Claims (total t p d) {s_name} :=\n"
                f"  let hv1 := total t\n"
                f"  let hv2 : ∀ {{x : Nat}}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b\n"
                f"  let ct0 := counters (t:=t) (p:=p) (d:=d)\n"
                f"  let l3 := (labels (p:=p) (t:=t) (d:=d)).1\n"
                f"  let l5 := (labels (p:=p) (t:=t) (d:=d)).2\n"
                f"  {proof_tree_str(node, PROOFS)}"
            )
            return s_name, f"({th_name} h sub)"
        sl, pl = emit_link_node(node[1], tag + "L", d - 1)
        sr, pr = emit_link_node(node[2], tag + "R", d - 1)
        return f"(.fork {sl} {sr})", f"⟨{pl},{pr}⟩"

    U = comp["union_bases"]
    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    s0_str, link_body = emit_link_node(comp["s0_tree"], "", chunk_depth)
    j_intro = (" _seen " + " ".join(f"j{k}" for k in range(len(path)))) if path else ""
    peel = "\n".join(make_peel_lines(path, tv0))

    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        header,
        "namespace F61Leaf",
        "open Wedge Wedge.Glued CertFive Q7.FiveReach Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)",
        *b_theorems,
        f"def s0 : Replay.Store := {s0_str}",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        "theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) : Replay.Claims (total t p d) s0 :=",
        f"  {link_body}",
        "private abbrev q := ReplayFast.Prog.seq",
        "set_option maxRecDepth 65536 in",
        "private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0",
        "set_option maxRecDepth 65536 in",
        f"private def pr : ReplayFast.Prog := {comp['prog_expr']}",
        "set_option maxRecDepth 65536 in",
        f"private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg {comp['depth']} (ReplayFast.evenMask {EVEN_MASK_N}) (s0_4, ReplayFast.get4 s0_4 0) pr",
        "set_option maxRecDepth 524288 in",
        "set_option maxHeartbeats 2000000000 in",
        f"private theorem out_ok : ReplayFast.get4 done.1 {sl0} = 0x{tv0:x} := by rfl",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        f"theorem last (f : Nat → Bool) (c : Replay.Claims f s0) : Replay.Sat f 0x{tv0:x} := by",
        "  have hs := ReplayFast.good4_fromStore2 (Replay.init c)",
        f"  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) {comp['depth']} {EVEN_MASK_N} hs (hs 0) pr).1",
        f"  have h := hg {sl0}",
        "  rw [out_ok] at h",
        "  exact h",
        "theorem coord (q : Word 6) (x : Nat) (b : x < 64) :",
        "    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by",
        "  constructor",
        "  · intro e; funext i; rw [← e, pack_bit]",
        "  intro e",
        "  obtain ⟨v, h⟩ := recover x b",
        "  rw [← h] at e ⊢",
        "  simp only [pack_bit] at e",
        "  rw [e]",
        "end F61Leaf",
        "",
        "open Wedge Q7.FiveReach CertFive F61Leaf",
        "set_option maxHeartbeats 4000000 in",
        f"theorem OMA.solution : OMA.{parent_mod}.H{h_idx} := by",
        f"  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_intro}",
        "  let p : Wedge.Path := fun i => (s i, q i)",
        "  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩",
        "  obtain ⟨t, u, h⟩ := projection p g",
        "  have cnt : jumps (List.ofFn s) = 5 := by",
        "    rw [sh]",
        "    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]",
        "    decide",
        "  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by",
        "    rw [List.ofFn_succ, jumps]",
        "    apply congrArg (changes (s 0))",
        "    unfold tailSides",
        "    apply congrArg List.ofFn",
        "    funext i",
        "    apply congrArg s",
        "    exact Fin.ext (by simp)",
        "  rw [← eq, cnt] at h",
        "  have ne : s 0 ≠ s 51 := by",
        "    have i := congrArg List.head? sh",
        "    have j := congrArg List.getLast? sh",
        "    rw [List.ofFn_succ] at i",
        "    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j",
        "    simp [List.replicate_succ] at i",
        "    simp [List.getLast?_append] at j",
        "    simp [i, j]",
        "  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by",
        "    intro x hx",
        "    have lt : x < 64 := by simp at hx; omega",
        "    exact Carries.port (has x hx) lt h",
        "  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩",
        "  have hsat := F61Leaf.last (total t p u) (F61Leaf.link (t:=t) (p:=p) (d:=u) hp incl)",
        peel,
    ]
    src = "\n".join(lines) + "\n"
    meta = {
        "target": target,
        "bytes": len(src.encode()),
        "sha256": hashlib.sha256(src.encode()).hexdigest(),
        "union_bases": U,
        "union_steps": comp["union_steps"],
        "max_slot": comp["max_slot"],
        "depth": comp["depth"],
        "packed_words": comp["packed_words"],
    }
    return src, meta




def pred_expr(var: int) -> str:
    col = (var - 1) % 64
    lay = (var - 1) // 64
    bstr = "true" if lay == 0 else "false"
    return f"∃ i, q i = (fun h : Fin 6 => ({col} : Nat).testBit h.val) ∧ (s i == s 0) = {bstr}"


def emit_collective_source(red_target: str, kids: list[dict], leaf_blobs: list, header: str, PROOFS: list[str]) -> tuple[str, dict]:
    """Emit ONE single-terminal Store4+ReplayFast collective proof directly closing red_target[:-3]."""
    assert red_target.endswith(".R1")
    node_target = red_target[:-3]
    parent_stem, h_idx = node_target.rsplit(".H", 1)
    parent_mod = "R_" + parent_stem.replace(".", "_")

    comp = compile_union_leaves(leaf_blobs)
    assert comp["max_slot"] <= 8192, f"max_slot {comp['max_slot']} > 8192"

    paths = [b["path"] for b in comp["branches"]]
    plen = 0
    while all(plen < len(p) for p in paths) and len({p[plen] for p in paths}) == 1:
        plen += 1
    suffixes = [p[plen:] for p in paths]

    b_theorems = []
    def emit_link_node(node, tag, d):
        if d == 0 or node[0] != "fork":
            s_name = f"st{tag}"
            th_name = f"b{tag}"
            b_theorems.append(f"private def {s_name} : Replay.Store := {store_expr_str(node)}")
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\n"
                f"set_option maxHeartbeats 90000000 in\n"
                f"private theorem {th_name} {{p : Wedge.Path}} {{d t}} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) : "
                f"Replay.Claims (total t p d) {s_name} :=\n"
                f"  let hv1 := total t\n"
                f"  let hv2 : ∀ {{x : Nat}}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b\n"
                f"  let ct0 := counters (t:=t) (p:=p) (d:=d)\n"
                f"  let l3 := (labels (p:=p) (t:=t) (d:=d)).1\n"
                f"  let l5 := (labels (p:=p) (t:=t) (d:=d)).2\n"
                f"  {proof_tree_str(node, PROOFS)}"
            )
            return s_name, f"({th_name} h sub)"
        sl, pl = emit_link_node(node[1], tag + "L", d - 1)
        sr, pr = emit_link_node(node[2], tag + "R", d - 1)
        return f"(.fork {sl} {sr})", f"⟨{pl},{pr}⟩"

    U = comp["union_bases"]
    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    s0_str, link_body = emit_link_node(comp["s0_tree"], "", chunk_depth)

    slots_list = ", ".join(f"ReplayFast.get4 done.1 {b['out_slot']}" for b in comp["branches"])
    vals_list = ", ".join(f"0x{b['target_val']:x}" for b in comp["branches"])
    rcases_pat = " | ".join("rfl" for _ in comp["branches"])
    collect_cases = [f"  · exact hg {b['out_slot']}" for b in comp["branches"]]

    def build_cases(idxs: list[int], depth: int, indent: str) -> list[str]:
        if len(idxs) == 1:
            bi = idxs[0]
            b = comp["branches"][bi]
            tv = b["target_val"]
            mem_prf = "List.Mem.head _" if bi == 0 else ("List.Mem.tail _ (" * bi + "List.Mem.head _" + ")" * bi)
            out = [f"{indent}have hsat : Replay.Sat (total t p u) 0x{tv:x} := F61Leaf.collect (total t p u) hc 0x{tv:x} ({mem_prf})"]
            out.extend(make_peel_lines(b["path"], tv, indent=indent))
            return out
        v = suffixes[idxs[0]][depth][0]
        assert all(suffixes[i][depth][0] == v for i in idxs), f"Inconsistent split var at depth {depth}"
        pos_idxs = [i for i in idxs if suffixes[i][depth][1] == 1]
        neg_idxs = [i for i in idxs if suffixes[i][depth][1] == 0]
        assert pos_idxs and neg_idxs
        jname = f"j{plen + depth}"
        out = [f"{indent}by_cases {jname} : {pred_expr(v)}"]
        pos_lines = build_cases(pos_idxs, depth + 1, indent + "  ")
        out.append(f"{indent}· " + pos_lines[0].lstrip())
        out.extend(pos_lines[1:])
        neg_lines = build_cases(neg_idxs, depth + 1, indent + "  ")
        out.append(f"{indent}· " + neg_lines[0].lstrip())
        out.extend(neg_lines[1:])
        return out

    cases_lines = build_cases(list(range(len(comp["branches"]))), 0, "  ")
    j_intro = (" _seen " + " ".join(f"j{k}" for k in range(plen))) if plen else ""

    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        header,
        "namespace F61Leaf",
        "open Wedge Wedge.Glued CertFive Q7.FiveReach Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)",
        *b_theorems,
        f"def s0 : Replay.Store := {s0_str}",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        "theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) : Replay.Claims (total t p d) s0 :=",
        f"  {link_body}",
        "private abbrev q := ReplayFast.Prog.seq",
        "set_option maxRecDepth 65536 in",
        "private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0",
        "set_option maxRecDepth 65536 in",
        f"private def pr : ReplayFast.Prog := {comp['prog_expr']}",
        "set_option maxRecDepth 65536 in",
        f"private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg {comp['depth']} (ReplayFast.evenMask {EVEN_MASK_N}) (s0_4, ReplayFast.get4 s0_4 0) pr",
        "set_option maxRecDepth 524288 in",
        "set_option maxHeartbeats 2000000000 in",
        f"private theorem outputs_ok : [{slots_list}] = [{vals_list}] := by rfl",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        f"theorem collect (f : Nat → Bool) (c : Replay.Claims f s0) : ∀ m ∈ ([{vals_list}] : List Nat), Replay.Sat f m := by",
        "  have hs := ReplayFast.good4_fromStore2 (Replay.init c)",
        f"  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) {comp['depth']} {EVEN_MASK_N} hs (hs 0) pr).1",
        "  intro m hm",
        "  rw [← outputs_ok] at hm",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm",
        f"  rcases hm with {rcases_pat}",
        *collect_cases,
        "theorem coord (q : Word 6) (x : Nat) (b : x < 64) :",
        "    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by",
        "  constructor",
        "  · intro e; funext i; rw [← e, pack_bit]",
        "  intro e",
        "  obtain ⟨v, h⟩ := recover x b",
        "  rw [← h] at e ⊢",
        "  simp only [pack_bit] at e",
        "  rw [e]",
        "end F61Leaf",
        "",
        "open Wedge Q7.FiveReach CertFive F61Leaf",
        "set_option maxHeartbeats 20000000 in",
        f"theorem OMA.solution : OMA.{parent_mod}.H{h_idx} := by",
        f"  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_intro}",
        "  let p : Wedge.Path := fun i => (s i, q i)",
        "  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩",
        "  obtain ⟨t, u, h⟩ := projection p g",
        "  have cnt : jumps (List.ofFn s) = 5 := by",
        "    rw [sh]",
        "    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]",
        "    decide",
        "  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by",
        "    rw [List.ofFn_succ, jumps]",
        "    apply congrArg (changes (s 0))",
        "    unfold tailSides",
        "    apply congrArg List.ofFn",
        "    funext i",
        "    apply congrArg s",
        "    exact Fin.ext (by simp)",
        "  rw [← eq, cnt] at h",
        "  have ne : s 0 ≠ s 51 := by",
        "    have i := congrArg List.head? sh",
        "    have j := congrArg List.getLast? sh",
        "    rw [List.ofFn_succ] at i",
        "    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j",
        "    simp [List.replicate_succ] at i",
        "    simp [List.getLast?_append] at j",
        "    simp [i, j]",
        "  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by",
        "    intro x hx",
        "    have lt : x < 64 := by simp at hx; omega",
        "    exact Carries.port (has x hx) lt h",
        "  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩",
        "  have hc : Replay.Claims (total t p u) F61Leaf.s0 := F61Leaf.link (t:=t) (p:=p) (d:=u) hp incl",
        *cases_lines,
    ]
    src = "\n".join(lines) + "\n"
    meta = {
        "target": node_target,
        "eliminated_reduction": red_target,
        "merged_leaves": len(kids),
        "bytes": len(src.encode()),
        "sha256": hashlib.sha256(src.encode()).hexdigest(),
        "union_bases": U,
        "union_steps": comp["union_steps"],
        "max_slot": comp["max_slot"],
        "depth": comp["depth"],
        "packed_words": comp["packed_words"],
    }
    return src, meta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--test-one", action="store_true", help="Emit & measure 1 single leaf + check 10 bottom reductions")
    ap.add_argument("--leaf-target", type=str, help="Emit a specific single leaf target")
    ap.add_argument("--out-dir", type=Path, default=COL / "f61" / "proofs")
    args = ap.parse_args()

    m = json.load(open(MAP_PATH))
    header, PROOFS = build_header_and_proofs()
    print(f"F61_HEADER + ReplayFast = {len(header.encode())} bytes, PROOFS = {len(PROOFS)}", flush=True)

    if args.test_one:
        lf0 = m["leaves"][0]
        blobs = load_leaves_from_bin({lf0["old_id"]})
        p, nn, sink, rn, rl = blobs[lf0["old_id"]]
        src, meta = emit_single_leaf_source(lf0["new_target"], (lf0["old_id"], p, nn, sink, rn, rl), header, PROOFS)
        args.out_dir.mkdir(parents=True, exist_ok=True)
        outp = args.out_dir / f"{lf0['new_target']}.lean"
        outp.write_text(src)
        print("SINGLE LEAF TEST:", json.dumps(meta, indent=2), flush=True)
        # Also test merging 1 bottom reduction (arity 2)
        red_ar = {r["target"]: r["arity"] for r in m["reductions"]}
        by_p = defaultdict(list)
        for lf in m["leaves"]:
            by_p[lf["new_target"].rsplit(".H", 1)[0]].append(lf)
        bot = [rt for rt, ar in red_ar.items() if len(by_p[rt]) == ar][:5]
        want = {lf["old_id"] for rt in bot for lf in by_p[rt]}
        bblobs = load_leaves_from_bin(want)
        for rt in bot:
            kids = by_p[rt]
            kblobs = [(k["old_id"], *bblobs[k["old_id"]]) for k in kids]
            c = compile_union_leaves(kblobs)
            print(f"  COLLECTIVE {rt[-24:]} (k={len(kids)}): bases={c['union_bases']} steps={c['union_steps']} max_sl={c['max_slot']} depth={c['depth']} words={c['packed_words']} prog_B={len(c['prog_expr'])}")
    elif args.leaf_target:
        lf = next(x for x in m["leaves"] if x["new_target"] == args.leaf_target)
        blobs = load_leaves_from_bin({lf["old_id"]})
        p, nn, sink, rn, rl = blobs[lf["old_id"]]
        src, meta = emit_single_leaf_source(lf["new_target"], (lf["old_id"], p, nn, sink, rn, rl), header, PROOFS)
        args.out_dir.mkdir(parents=True, exist_ok=True)
        outp = args.out_dir / f"{lf['new_target']}.lean"
        outp.write_text(src)
        print("EMITTED:", json.dumps(meta))


if __name__ == "__main__":
    main()
