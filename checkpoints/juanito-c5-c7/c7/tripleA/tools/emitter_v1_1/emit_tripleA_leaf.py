#!/usr/bin/env python3
"""
Deterministic TripleA compact leaf emitter (ZERO SAT/path search).
Projects archived tripleA_work/res.txt along each compact leaf's physical cell
occupancy hypotheses (from tripleA_compact_manifest.json), compiles the live
resolution DAG onto a balanced Store4 ReplayFast.packedGroup program (evenMask 13),
and emits a standalone OMA proof file proofs/<target>.lean (<= 500 KB).
"""
import argparse, hashlib, json, os, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
PREAMBLE_PATH = WORK / "tripleA_preamble.lean"

EVEN_MASK_13 = ((1 << (128 * 13)) - 1) // 3

def rf_res(x: int, y: int) -> int:
    m = (x & (y >> 1)) & EVEN_MASK_13
    if m == 0:
        m = (y & (x >> 1)) & EVEN_MASK_13
        if m == 0:
            return x
        p = m ^ (m & (m - 1))
        return (y ^ p) | (x ^ (p << 1))
    p = m ^ (m & (m - 1))
    return (x ^ p) | (y ^ (p << 1))

def load_res_dag(res_path: Path):
    cid_to_idx = {}
    idx_to_cid = []
    is_base, base_mask, a_idx, b_idx, pivots = [], [], [], [], []
    with res_path.open() as f:
        for line in f:
            parts = line.split()
            cid = int(parts[0])
            idx = len(is_base)
            cid_to_idx[cid] = idx
            idx_to_cid.append(cid)
            if len(parts) == 2:
                is_base.append(True); base_mask.append(int(parts[1]))
                a_idx.append(-1); b_idx.append(-1); pivots.append(-1)
            else:
                is_base.append(False); base_mask.append(0)
                a_idx.append(cid_to_idx[int(parts[2])])
                b_idx.append(cid_to_idx[int(parts[3])])
                pivots.append(int(parts[4]))
    return (is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid)

def restrict_dag_hyps(root_dag, hyps):
    """Apply all (var, val) restrictions simultaneously in one O(N) pass, then backward-slice live nodes."""
    is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid = root_dag
    assign_map = {v: b for v, b in hyps}
    M = len(is_base)
    rep = [0] * M
    rmask = [0] * M
    na = [0] * M
    nb = [0] * M
    for i in range(M):
        if is_base[i]:
            rep[i] = i; rmask[i] = base_mask[i]
            continue
        k = pivots[i]
        if k in assign_map:
            r = rep[b_idx[i]] if assign_map[k] else rep[a_idx[i]]
            rep[i] = r; rmask[i] = rmask[r]
            continue
        ra = rep[a_idx[i]]; rb = rep[b_idx[i]]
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
    target_val = rmask[root]

    # Backward reachability from root
    seen = bytearray(M)
    stack = [root]
    seen[root] = 1
    while stack:
        u = stack.pop()
        if is_base[u]:
            continue
        ra = na[u]; rb = nb[u]
        if not seen[ra]: seen[ra] = 1; stack.append(ra)
        if not seen[rb]: seen[rb] = 1; stack.append(rb)

    used_base_indices = [i for i in range(M) if seen[i] and is_base[i]]
    live_steps = [(i, na[i], nb[i], rmask[i]) for i in range(M) if seen[i] and not is_base[i]]
    return used_base_indices, live_steps, root, target_val

def load_physical_clauses(ta_dir: Path):
    old_cwd = os.getcwd()
    try:
        os.chdir(ta_dir)
        sys.path.insert(0, str(ta_dir))
        import physical
        return physical.C
    finally:
        os.chdir(old_cwd)

def clause_proof_call(C, cid: int) -> str:
    """Exact mirror of tripleA_work/link.py call(cid)."""
    c = C[cid - 1]
    a = c[0]; x = (abs(a) - 1) % 64; s = (abs(a) - 1) // 64
    if abs(a) >= 345:
        if a > 0:
            return "(finish h)"
        n, j = divmod(-a - 345, 7)
        if not n:
            r = f"start h {j+1}"
        else:
            r = ("inc" if c[-1] < 345 else "prev") + f" h {n-1} {j+1}"
    elif -a >= 281:
        r = f"pinD h {-a-281} {(c[-1]-1)//64}"
    elif -a >= 257:
        r = f"conC h {(-a-257)//2}"
    elif -a >= 129:
        r = f"bitC h {x} {s-2} {((c[-1]-257)%12)//2}"
    elif len(c) == 1:
        r = ("pinC" if a > 0 else "forced") + f" h {x} {s}"
    elif a > 0:
        if len(c) == 2:
            r = f"filled h {x}"
        else:
            xs = [(n - 1) % 64 for n in c]
            u = xs[0] ^ 1
            r = f"row h {u} {s} {xs}"
    elif len(c) == 4:
        if all((x ^ y).bit_count() == 1 for x, y in [(abs(a) - 1, abs(v) - 1) for v in c[1:]]):
            r = f"up h {-a} {[-z for z in c[1:]]}"
        else:
            r = f"cycle h {[-z for z in c]}"
    else:
        r = f"low h {-a} {list(c[1:7])}"
    return "(" + r + " (by decide))"

def build_balanced_store(items):
    if len(items) == 1:
        return ("tip", items[0])
    return ("fork", build_balanced_store(items[0::2]), build_balanced_store(items[1::2]))

def pack_mask_bits(mask: int) -> int:
    bits = [b for b in range(mask.bit_length()) if (mask >> b) & 1]
    assert len(bits) <= 16 and all(0 < b < 2048 for b in bits), f"bad mask bits: {bits}"
    v = 0
    for b in reversed(bits):
        v = (v << 11) | b
    return v

def store_expr_str(node):
    if node[0] == "fork":
        return f"(.fork {store_expr_str(node[1])} {store_expr_str(node[2])})"
    _, (_, mask) = node
    return f"(leaf 0x{pack_mask_bits(mask):x})"

def proof_tree_str(node, C):
    if node[0] == "fork":
        return f"⟨{proof_tree_str(node[1], C)},{proof_tree_str(node[2], C)}⟩"
    _, (cid, _) = node
    return clause_proof_call(C, cid)

def encode_packed_prog(toks, max_depth=6):
    # Fail-closed 15-bit token packing guard (slot<<2|tag, slot in 0..8191, token in 0..32767)
    for idx_t, t in enumerate(toks):
        assert 0 <= t < 32768, f"15-bit token overflow at {idx_t}: {t}"
        assert (t >> 2) < 8192, f"slot index >= 8192 at {idx_t}: {t >> 2}"
    MASK = (1 << 60) - 1
    words = []
    for i in range(0, len(toks), 4):
        w = 0
        for j in range(4):
            if i + j < len(toks):
                w |= (toks[i + j] << (15 * j))
        words.append(w)
    while len(words) % 4 != 0:
        words.append(0)
    groups = []
    decoded_words = []
    i = 0
    while i < len(words):
        leaves = min(1 << max_depth, 1 << (((len(words) - i) // 4).bit_length() - 1))
        count = leaves * 4
        n = sum(words[i + j] << (60 * j) for j in range(count))
        d = leaves.bit_length() - 1
        groups.append(f"(ReplayFast.packedGroup {d} 0x{n:x})")
        z = n
        for _ in range(count):
            decoded_words.append(z & MASK)
            z >>= 60
        assert z == 0, "packedGroup high bits non-zero"
        i += count
    # Exact roundtrip decode check from packed words back to token list
    assert decoded_words == words, "packedGroup word roundtrip mismatch"
    decoded_toks = [(w >> (15 * j)) & 0x7FFF for w in decoded_words for j in range(4)]
    assert decoded_toks[:len(toks)] == list(toks), "token list roundtrip mismatch"
    assert all(t == 0 for t in decoded_toks[len(toks):]), "non-zero padding token"
    def join(xs):
        if len(xs) == 1:
            return xs[0]
        m = len(xs) // 2
        return f"(q {join(xs[:m])} {join(xs[m:])})"
    return join(groups), len(words)

def compile_leaf_prog(used_bases, live_steps, root_idx, target_val, base_mask, idx_to_cid):
    # Map each used base index to slot 0..U-1
    U = len(used_bases)
    base_to_slot = {bi: sl for sl, bi in enumerate(used_bases)}
    items = [(idx_to_cid[bi], base_mask[bi]) for bi in used_bases]

    if not live_steps:
        gslot = base_to_slot[root_idx]
        assert items[gslot][1] == target_val
        toks = [(gslot << 2) | 1]
        expr, nw = encode_packed_prog(toks, max_depth=6)
        return items, U, 6, expr, nw

    use_cnt = {}
    last_use = {}
    for step_i, (nid, a, b, _) in enumerate(live_steps):
        use_cnt[a] = use_cnt.get(a, 0) + 1
        use_cnt[b] = use_cnt.get(b, 0) + 1
        last_use[a] = step_i
        last_use[b] = step_i

    id_to_slot = {bi: sl for sl, bi in enumerate(used_bases)}
    sim_store = {sl: items[sl][1] for sl in range(U)}
    nxt = U
    free_s = []
    max_sl = U
    cur_acc_id = used_bases[0]
    sim_acc = sim_store[0]
    toks = []

    for step_i, (nid, a, b, vc) in enumerate(live_steps):
        if a == cur_acc_id and b in id_to_slot:
            sb = id_to_slot[b]
            toks.append((sb << 2) | 2)
            sim_acc = rf_res(sim_acc, sim_store[sb])
        elif b == cur_acc_id and a in id_to_slot:
            sa = id_to_slot[a]
            toks.append((sa << 2) | 2)
            sim_acc = rf_res(sim_acc, sim_store[sa])
        else:
            sa, sb = id_to_slot[a], id_to_slot[b]
            toks.append((sa << 2) | 1)
            toks.append((sb << 2) | 2)
            sim_acc = rf_res(sim_store[sa], sim_store[sb])
        assert sim_acc == vc, f"rf_res mismatch at step {step_i} (nid={nid})"
        cur_acc_id = nid
        for mx in (a, b):
            if mx not in base_to_slot and last_use.get(mx, -1) == step_i and mx in id_to_slot:
                free_s.append(id_to_slot.pop(mx))
        need_put = False
        if nid != root_idx:
            if use_cnt.get(nid, 0) > 1:
                need_put = True
            elif step_i + 1 < len(live_steps):
                na, nb = live_steps[step_i + 1][1], live_steps[step_i + 1][2]
                if na != nid and nb != nid:
                    need_put = True
        if need_put:
            dst = free_s.pop() if free_s else nxt
            if dst == nxt:
                nxt += 1
            if nxt > max_sl:
                max_sl = nxt
            id_to_slot[nid] = dst
            sim_store[dst] = sim_acc
            toks.append((dst << 2) | 3)

    assert sim_acc == target_val
    depth = 6 if max_sl <= 4096 else 7
    assert max_sl <= 8192, f"max_sl={max_sl} exceeds 15-bit token slot cap 8192 (indices 0..8191)"
    assert max_sl <= (1 << (2 * depth)), f"max_sl={max_sl} exceeds depth {depth}"
    expr, nw = encode_packed_prog(toks, max_depth=6)
    return items, max_sl, depth, expr, nw

def emit_leaf_source(leaf_meta: dict, root_dag, C, preamble: str) -> tuple[str, dict]:
    target = leaf_meta["target"]
    parent_mod = leaf_meta["parent_mod"]
    parent_field = leaf_meta["parent_field"]
    hyps = leaf_meta["hyps"]  # list of [var, bool]

    is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid = root_dag
    used_bases, live_steps, root_idx, target_val = restrict_dag_hyps(root_dag, hyps)

    # Verify every set bit in target_val is falsified by hyps
    hyp_by_bit = {}
    for idx_h, (v, val) in enumerate(hyps):
        # If val=True, neg v (bit 2*v+1) is false; if val=False, pos v (bit 2*v) is false
        bit = (2 * v + 1) if val else (2 * v)
        hyp_by_bit[bit] = (idx_h, v, val)
    set_bits = [b for b in range(target_val.bit_length()) if (target_val >> b) & 1]
    for b in set_bits:
        assert b in hyp_by_bit, f"Unexpected bit {b} in target_val for {target}"

    items, max_sl, depth, expr, nw = compile_leaf_prog(
        used_bases, live_steps, root_idx, target_val, base_mask, idx_to_cid
    )

    s0_tree = build_balanced_store(items)
    # Chunk link proofs into subtrees of <= 32 clauses
    b_theorems = []
    def emit_link_node(node, tag, d):
        if d == 0 or node[0] != "fork":
            s_name = f"st{tag}"
            th_name = f"b{tag}"
            se = store_expr_str(node)
            pe = proof_tree_str(node, C)
            b_theorems.append(f"private def {s_name} : Replay.Store := {se}")
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\n"
                f"set_option maxHeartbeats 90000000 in\n"
                f"private theorem {th_name} {{p : Wedge.Path}} {{d t}} (h : Q7.OrbitH7.Physical d t p) : "
                f"Replay.Claims (Q7.OrbitH7.ext p d) {s_name} :=\n  {pe}"
            )
            return s_name, f"({th_name} h)"
        ls, lp = emit_link_node(node[1], tag + "L", d - 1)
        rs, rp = emit_link_node(node[2], tag + "R", d - 1)
        return f"(.fork {ls} {rs})", f"⟨{lp},{rp}⟩"

    U = len(items)
    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    s0_str, link_body = emit_link_node(s0_tree, "", chunk_depth)

    j_names = [f"j{i}" for i in range(len(hyps))]
    j_str = (" " + " ".join(j_names)) if j_names else ""

    # Build peel proof for each bit in set_bits
    peel_cases = []
    for b in set_bits:
        idx_h, v, val = hyp_by_bit[b]
        x = (v - 1) % 64
        s = (v - 1) // 64
        if val:
            peel_cases.append(
                f"  · change Q7.OrbitH7.ext p d {v} ≠ false\n"
                f"    have hv : Q7.OrbitH7.ext p d {v} = true := by\n"
                f"      rw [Q7.OrbitH7.before (by decide)]\n"
                f"      have hcell := (Q7.OrbitH7.cell (p := p) (x := {x}) (s := {s}) (by decide) (by decide)).mpr\n"
                f"      apply hcell\n"
                f"      obtain ⟨i, hi, hs⟩ := j{idx_h}.mpr trivial\n"
                f"      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩\n"
                f"    simp [hv]"
            )
        else:
            peel_cases.append(
                f"  · change Q7.OrbitH7.ext p d {v} ≠ true\n"
                f"    intro hv\n"
                f"    rw [Q7.OrbitH7.before (by decide)] at hv\n"
                f"    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := {x}) (s := {s}) (by decide) (by decide)).mp hv\n"
                f"    have hpred : (∃ i : Fin 52, (z i).2.val = {x} ∧ (z i).1 {'=' if s == 0 else '≠'} (z 0).1) :=\n"
                f"      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩\n"
                f"    exact (j{idx_h}.mp hpred)"
            )

    if set_bits:
        bits_list = "[" + ", ".join(str(b) for b in set_bits) + "]"
        rcases_pat = " | ".join(["rfl"] * len(set_bits))
        peel_block = [
            f"  refine peel_all {bits_list} 0x{target_val:x} hsat ?_ (by rfl)",
            f"  intro k hk",
            f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk",
            f"  rcases hk with {rcases_pat}" if len(set_bits) > 1 else "  subst hk",
            *peel_cases,
        ]
    else:
        peel_block = [
            f"  exact peel_all [] 0x0 hsat (by intro k hk; cases hk) rfl"
        ]

    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        preamble,
        "namespace TripleALeaf",
        "open Wedge CertH7 Q7.OrbitH7 Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)",
        *b_theorems,
        f"def s0 : Store := {s0_str}",
        f"set_option maxRecDepth 65536 in",
        f"set_option maxHeartbeats 90000000 in",
        f"theorem link {{p : Wedge.Path}} {{d t}} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=",
        f"  {link_body}",
        "private abbrev q := ReplayFast.Prog.seq",
        "set_option maxRecDepth 65536 in",
        "private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0",
        f"set_option maxRecDepth 65536 in",
        f"private def pr : ReplayFast.Prog := {expr}",
        f"set_option maxRecDepth 524288 in",
        f"set_option maxHeartbeats 2000000000 in",
        f"private theorem ok : (ReplayFast.runProg {depth} (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x{target_val:x} := by rfl",
        f"theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x{target_val:x} :=",
        f"  ReplayFast.finish_target {depth} 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok",
        "end TripleALeaf",
        "",
        "open Wedge CertH7 Q7.OrbitH7 in",
        f"theorem OMA.solution : OMA.{parent_mod}.{parent_field} := by",
        f"  intro z inj adj ends l holes seen dbl{j_str}",
        "  let p : Wedge.Path := Wedge.restore27 z",
        "  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z",
        "  have hord : Wedge.Good p := by",
        "    refine ⟨?_, ?_⟩",
        "    · intro i j eq",
        "      apply inj",
        "      apply Prod.ext",
        "      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq",
        "      · apply Fin.ext",
        "        rw [← hcol i, ← hcol j]",
        "        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq",
        "    · intro i j",
        "      rw [← adj i j]",
        "      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)",
        "      · left; refine ⟨h1, ?_⟩",
        "        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2",
        "        rw [hcol i, hcol j] at ha; exact ha",
        "      · right; refine ⟨h1, Fin.ext ?_⟩",
        "        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2",
        "      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩",
        "        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true",
        "        rw [hcol i, hcol j]; exact h2",
        "      · right; refine ⟨h1, Wedge.pack_injective ?_⟩",
        "        change Wedge.col p i = Wedge.col p j",
        "        rw [hcol i, hcol j]; exact congrArg Fin.val h2",
        "  obtain ⟨t, d, sh⟩ := Wedge.projection p hord",
        "  have htl : ∀ x, x ∈ t ↔ x ∈ l := by",
        "    intro x",
        "    rw [sh.seen, seen]",
        "    constructor <;> rintro ⟨i, hi⟩",
        "    · exact ⟨i, by rw [← hcol i]; exact hi⟩",
        "    · exact ⟨i, by rw [hcol i]; exact hi⟩",
        "  have hemp : (Wedge.emptyCols t).length = 19 := by",
        "    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by",
        "      unfold Wedge.emptyCols Wedge.cube",
        "      apply List.filter_congr",
        "      intro x _",
        "      by_cases hx : x ∈ l",
        "      · have ht : x ∈ t := (htl x).mpr hx",
        "        simp [List.contains_iff_mem, hx, ht]",
        "      · have ht : x ∉ t := fun h => hx ((htl x).mp h)",
        "        simp [List.contains_iff_mem, hx, ht]",
        "    rw [heq]",
        "    exact holes",
        "  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by",
        "    have hc := sh.capacity.1",
        "    omega",
        "  rw [hk] at sh",
        "  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by",
        "    intro x hx",
        "    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx",
        "    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩",
        "  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩",
        "  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys",
        f"  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x{target_val:x} := TripleALeaf.last (Q7.OrbitH7.ext p d) hc",
        *peel_block,

    ]
    src = "\n".join(lines) + "\n"
    info = {
        "target": target,
        "used_bases": len(used_bases),
        "live_steps": len(live_steps),
        "max_slot": max_sl,
        "depth": depth,
        "words": nw,
        "bytes": len(src.encode("utf-8")),
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
        "set_bits": set_bits,
        "packing_guard": {"ok": True, "max_slot_count": max_sl, "max_slot_le_8192": max_sl <= 8192, "all_tokens_15bit": True, "roundtrip_exact": True},
    }
    return src, info

def main():
    ap = argparse.ArgumentParser(description="Deterministic TripleA compact leaf emitter")
    ap.add_argument("--res", type=Path, default=TA / "res.txt")
    ap.add_argument("--manifest", type=Path, default=TA / "tripleA_compact_manifest.json")
    ap.add_argument("--triple-dir", type=Path, default=TA)
    ap.add_argument("--preamble", type=Path, default=PREAMBLE_PATH)
    ap.add_argument("--out-dir", type=Path, default=TA / "leaves")
    ap.add_argument("--indices", type=int, nargs="*", help="Leaf indices (0..259) to emit")
    ap.add_argument("--all", action="store_true", help="Emit all compact leaves")
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    man = json.loads(args.manifest.read_text())
    leaves = man["compact_leaves"]
    preamble = args.preamble.read_text()
    C = load_physical_clauses(args.triple_dir)
    t0 = time.time()
    root_dag = load_res_dag(args.res)
    print(f"[emit_tripleA_leaf] loaded res.txt in {time.time()-t0:.2f}s", flush=True)

    idxs = list(range(len(leaves))) if args.all else (args.indices or [0])
    for idx in idxs:
        lm = leaves[idx]
        src, info = emit_leaf_source(lm, root_dag, C, preamble)
        out_p = args.out_dir / f"{lm['target']}.lean"
        out_p.write_text(src)
        print(f"  leaf[{idx}] {lm['target']}: steps={info['live_steps']} bases={info['used_bases']} bytes={info['bytes']} sha={info['sha256'][:12]}", flush=True)

if __name__ == "__main__":
    main()
