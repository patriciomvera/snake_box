#!/usr/bin/env python3
"""
Indexed-Bank-v1 + Store4 (ReplayFast) Emitter for C5.H2.H1 (ZH5 and F61).
ZERO SAT search -- replays archived zh5_leaves.bin / f61_leaves.bin verbatim.
"""
import argparse, hashlib, json, os, struct, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
LEAF_REF = Path("/workspace/snake-in-the-box-q7/c5_recon/term/leaf24432.lean")
TRIPLEA_PREAMBLE = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/tripleA_preamble.lean")
R1_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1"


def build_standalone_replay_fast() -> str:
    tp = TRIPLEA_PREAMBLE.read_text().splitlines()
    i0 = next(i for i, l in enumerate(tp) if l.strip() == "namespace ReplayFast")
    i1 = next(i for i in range(i0 + 1, len(tp)) if tp[i].strip() == "end ReplayFast")
    rf_lines = tp[i0 : i1 + 1]
    out = []
    skip = False
    for l in rf_lines:
        if l.startswith("def fromStore2 "):
            skip = True
            continue
        if skip and l.startswith("inductive Prog "):
            skip = False
        if not skip:
            out.append(l.replace("Replay.Sat", "Sat"))
    body = "\n".join(out)
    inject = """namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
end Replay

namespace ReplayFast

abbrev Sat := Replay.Sat
"""
    body = body.replace("namespace ReplayFast\n", inject, 1)
    idx4_block = """
inductive Idx4 where
  | tip : Nat → Idx4
  | node : Idx4 → Idx4 → Idx4 → Idx4 → Idx4

def build4 (b : Nat → Nat) : Idx4 → Store4
  | .tip i => .tip (b i)
  | .node a c d e => .node (build4 b a) (build4 b c) (build4 b d) (build4 b e)

def allLt (n : Nat) : Idx4 → Bool
  | .tip i => decide (i < n)
  | .node a c d e => allLt n a && allLt n c && allLt n d && allLt n e

theorem good4_build4 {f : Nat → Bool} {b : Nat → Nat} {n : Nat}
    (hb : ∀ i < n, Sat f (b i)) : ∀ t : Idx4, allLt n t = true → Good4 f (build4 b t)
  | .tip i, h => fun _ => hb i (of_decide_eq_true h)
  | .node a c d e, h => by
    simp only [allLt, Bool.and_eq_true] at h
    have ha := good4_build4 hb a h.1.1.1
    have hc := good4_build4 hb c h.1.1.2
    have hd := good4_build4 hb d h.1.2
    have he := good4_build4 hb e h.2
    intro j
    simp only [build4, get4]
    split
    · split
      · exact ha (j / 4)
      · exact hc (j / 4)
    · split
      · exact hd (j / 4)
      · exact he (j / 4)

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i v

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast"""
    body = body.replace("end ReplayFast", idx4_block, 1)
    return body


def pack_clause_bits(bits: list[int], bits_per_lit: int) -> int:
    v = 0
    for idx, b in enumerate(bits):
        v |= (b + 1) << (idx * bits_per_lit)
    return v


def build_bank_fn_expr(clause_bits_list: list[list[int]], bits_per_lit: int, max_lits: int, page_size: int = 16) -> str:
    packed = [pack_clause_bits(bs, bits_per_lit) for bs in clause_bits_list]
    pages = [packed[i : i + page_size] for i in range(0, len(packed), page_size)]

    def page_tree(lo: int, hi: int) -> str:
        if lo + 1 == hi:
            pg = pages[lo]
            return "[" + ",".join(hex(x) for x in pg) + "]"
        mid = (lo + hi) // 2
        return f"(if page<{mid} then {page_tree(lo, mid)} else {page_tree(mid, hi)})"

    mask = (1 << bits_per_lit) - 1
    tree_str = page_tree(0, len(pages))
    return (
        f"(fun j : Nat =>\n"
        f"    let page := j / {page_size}\n"
        f"    let k := j % {page_size}\n"
        f"    let pg : List Nat := {tree_str}\n"
        f"    let code := pg[k]?.getD 0\n"
        f"    ((List.range {max_lits}).foldl (fun (st : Nat × Nat) _ =>\n"
        f"      if st.1 == 0 then st else (st.1 >>> {bits_per_lit}, st.2 ||| (1 <<< ((st.1 &&& {mask}) - 1)))) (code, 0)).2)"
    )


def build_bank_theorem(bank_name: str, bank_fn_expr: str) -> str:
    return (
        f"set_option maxRecDepth 65536 in\n"
        f"set_option maxHeartbeats 2000000000 in\n"
        f"theorem {bank_name} : ∃ b : Nat → Nat, b = {bank_fn_expr} := ⟨_, rfl⟩\n"
    )


def build_idx4_and_slots(bank_idxs_and_masks: list[tuple[int, int]]):
    def rec(xs, i=0, stride=1):
        if len(xs) == 1:
            return ("tip", xs[0], i)
        n = len(xs)
        q, r = divmod(n, 4)
        chunks = []
        pos = 0
        for c in range(4):
            sz = q + (1 if c < r else 0)
            if sz > 0:
                chunks.append(xs[pos : pos + sz])
                pos += sz
            else:
                chunks.append([xs[0]])
        return (
            "node",
            rec(chunks[0], i, stride * 4),
            rec(chunks[1], i + stride, stride * 4),
            rec(chunks[2], i + 2 * stride, stride * 4),
            rec(chunks[3], i + 3 * stride, stride * 4),
        )
    tree = rec(bank_idxs_and_masks)
    slot_map = {}
    def walk(node):
        if node[0] == "tip":
            bidx, m = node[1]
            if bidx not in slot_map:
                slot_map[bidx] = (node[2], m)
        else:
            for c in node[1:]:
                walk(c)
    walk(tree)
    return tree, slot_map


def idx4_expr_str(node) -> str:
    if node[0] == "tip":
        return f"(.tip {node[1][0]})"
    return f"(.node {idx4_expr_str(node[1])} {idx4_expr_str(node[2])} {idx4_expr_str(node[3])} {idx4_expr_str(node[4])})"


def encode_store4_prog(tokens: list[int]) -> tuple[str, int]:
    while len(tokens) % 4 != 0:
        tokens.append(0)
    words = []
    for i in range(0, len(tokens), 4):
        w = tokens[i] | (tokens[i + 1] << 15) | (tokens[i + 2] << 30) | (tokens[i + 3] << 45)
        words.append(w)
    while len(words) % 4 != 0:
        words.append(0)
    chunks = []
    for i in range(0, len(words), 4):
        x = words[i] | (words[i + 1] << 60) | (words[i + 2] << 120) | (words[i + 3] << 180)
        chunks.append((0, x))
    groups = []
    idx = 0
    while idx < len(chunks):
        d = 0
        while d < 4 and idx + (1 << (d + 1)) <= len(chunks):
            d += 1
        span = 1 << d
        val = 0
        for k in range(span):
            val |= chunks[idx + k][1] << (240 * k)
        groups.append(f"(pg {d} 0x{val:x})")
        idx += span
    def fold_seq(xs):
        if len(xs) == 1:
            return xs[0]
        m = len(xs) // 2
        return f"(q {fold_seq(xs[:m])} {fold_seq(xs[m:])})"
    return fold_seq(groups), len(words)


def compile_single_leaf_store4(roots_bidx_mask, steps, even_mask_val: int, max_slots: int = 8192):
    unique_bidxs = []
    seen_b = set()
    for _, bidx, m in roots_bidx_mask:
        if bidx not in seen_b:
            seen_b.add(bidx)
            unique_bidxs.append((bidx, m))
    idx4_tree, bidx_slot = build_idx4_and_slots(unique_bidxs)
    max_init_slot = max(s for s, _ in bidx_slot.values())
    next_slot = max_init_slot + 1
    last_use = {}
    for pos, (lidx, a, b, k, m) in enumerate(steps):
        last_use[a] = pos
        last_use[b] = pos
    loc_slot = {}
    store = {}
    for lidx, bidx, m in roots_bidx_mask:
        s, mm = bidx_slot[bidx]
        assert mm == m
        loc_slot[lidx] = s
        store[s] = m
    free_slots = []
    root_slots = set(s for s, _ in bidx_slot.values())
    tokens = []
    acc_slot = None
    for pos, (lidx, a, b, k, m) in enumerate(steps):
        sa = loc_slot[a]
        sb = loc_slot[b]
        ma = store[sa]
        mb = store[sb]
        p1 = (ma & (mb >> 1)) & even_mask_val
        p2 = (mb & (ma >> 1)) & even_mask_val
        chosen = None
        if p1 != 0:
            b1 = p1 ^ (p1 & (p1 - 1))
            r1 = (ma ^ b1) | (mb ^ (b1 << 1))
            if r1 == m:
                chosen = (sa, sb)
        if chosen is None and p2 != 0:
            b2 = p2 ^ (p2 & (p2 - 1))
            r2 = (mb ^ b2) | (ma ^ (b2 << 1))
            if r2 == m:
                chosen = (sb, sa)
        assert chosen is not None, f"ReplayFast.res mismatch at step {pos} (k={k})"
        sx, sy = chosen
        if acc_slot != sx:
            tokens.append((sx << 2) | 1)
        tokens.append((sy << 2) | 2)
        if last_use.get(a, -1) == pos and sa not in root_slots:
            free_slots.append(sa)
        if b != a and last_use.get(b, -1) == pos and sb not in root_slots:
            free_slots.append(sb)
        if pos < len(steps) - 1 and last_use.get(lidx, -1) > pos:
            if free_slots:
                dst = free_slots.pop()
            else:
                dst = next_slot
                next_slot += 1
            tokens.append((dst << 2) | 3)
            loc_slot[lidx] = dst
            store[dst] = m
            acc_slot = dst
        else:
            loc_slot[lidx] = -1
            acc_slot = -1
    max_used_slot = max(max_init_slot, next_slot - 1)
    assert max_used_slot < max_slots, f"slot overflow: {max_used_slot} >= {max_slots}"
    depth = 1
    while (4 ** depth) <= max_used_slot:
        depth += 1
    final_mask = steps[-1][4] if steps else roots_bidx_mask[0][2]
    if not steps:
        s0 = bidx_slot[roots_bidx_mask[0][1]][0]
        tokens.append((s0 << 2) | 1)
    return idx4_tree, tokens, depth, final_mask, max_used_slot


def compile_single_leaf_store4_chunked(roots_bidx_mask, steps, even_mask_val: int, chunk_steps: int = 2000, max_slots: int = 8192):
    unique_bidxs = []
    seen_b = set()
    for _, bidx, m in roots_bidx_mask:
        if bidx not in seen_b:
            seen_b.add(bidx)
            unique_bidxs.append((bidx, m))
    idx4_tree, bidx_slot = build_idx4_and_slots(unique_bidxs)
    max_init_slot = max(s for s, _ in bidx_slot.values())
    next_slot = max_init_slot + 1
    last_use = {}
    for pos, (lidx, a, b, k, m) in enumerate(steps):
        last_use[a] = pos
        last_use[b] = pos
    loc_slot = {}
    store = {}
    slot_owner = {}
    for lidx, bidx, m in roots_bidx_mask:
        s, mm = bidx_slot[bidx]
        assert mm == m
        loc_slot[lidx] = s
        store[s] = m
        slot_owner[s] = lidx
    free_slots = []
    root_slots = set(s for s, _ in bidx_slot.values())
    chunks = []
    cur_tokens = []
    written_in_chunk = set()
    acc_slot = None
    n_steps = len(steps)
    for pos, (lidx, a, b, k, m) in enumerate(steps):
        sa = loc_slot[a]
        sb = loc_slot[b]
        ma = store[sa]
        mb = store[sb]
        p1 = (ma & (mb >> 1)) & even_mask_val
        p2 = (mb & (ma >> 1)) & even_mask_val
        chosen = None
        if p1 != 0:
            b1 = p1 ^ (p1 & (p1 - 1))
            r1 = (ma ^ b1) | (mb ^ (b1 << 1))
            if r1 == m:
                chosen = (sa, sb)
        if chosen is None and p2 != 0:
            b2 = p2 ^ (p2 & (p2 - 1))
            r2 = (mb ^ b2) | (ma ^ (b2 << 1))
            if r2 == m:
                chosen = (sb, sa)
        assert chosen is not None, f"ReplayFast.res mismatch at step {pos} (k={k})"
        sx, sy = chosen
        if acc_slot != sx:
            cur_tokens.append((sx << 2) | 1)
        cur_tokens.append((sy << 2) | 2)
        if last_use.get(a, -1) == pos and sa not in root_slots:
            free_slots.append(sa)
        if b != a and last_use.get(b, -1) == pos and sb not in root_slots:
            free_slots.append(sb)
        if pos < n_steps - 1 and last_use.get(lidx, -1) > pos:
            if free_slots:
                dst = free_slots.pop()
            else:
                dst = next_slot
                next_slot += 1
            cur_tokens.append((dst << 2) | 3)
            loc_slot[lidx] = dst
            store[dst] = m
            slot_owner[dst] = lidx
            written_in_chunk.add(dst)
            acc_slot = dst
        else:
            loc_slot[lidx] = -1
            acc_slot = -1
        # Chunk boundary (not on final step)
        if chunk_steps > 0 and pos < n_steps - 1 and ((pos + 1) % chunk_steps == 0):
            carry_list = [
                (s, store[s])
                for s in sorted(written_in_chunk)
                if last_use.get(slot_owner.get(s, -1), -1) > pos
            ]
            chunks.append((cur_tokens, carry_list))
            cur_tokens = []
            written_in_chunk = set()
            acc_slot = None
    max_used_slot = max(max_init_slot, next_slot - 1)
    assert max_used_slot < max_slots, f"slot overflow: {max_used_slot} >= {max_slots}"
    depth = 1
    while (4 ** depth) <= max_used_slot:
        depth += 1
    final_mask = steps[-1][4] if steps else roots_bidx_mask[0][2]
    if not steps:
        s0 = bidx_slot[roots_bidx_mask[0][1]][0]
        cur_tokens.append((s0 << 2) | 1)
    chunks.append((cur_tokens, []))
    return idx4_tree, chunks, depth, final_mask, max_used_slot


def load_zh5_data():
    h5_dir = WORK / "unpacked/Higher-5/H5"
    sys.path.insert(0, str(h5_dir))
    old_cwd = os.getcwd()
    os.chdir(h5_dir)
    if "physical" in sys.modules:
        del sys.modules["physical"]
    import physical as phys_zh5
    os.chdir(old_cwd)
    C_zh5 = phys_zh5.C
    firstCycle = phys_zh5.firstCycle
    charges = phys_zh5.charges

    def clause_call(idx):
        c = C_zh5[idx]
        a = c[0]; x = (abs(a) - 1) % 64; s = (abs(a) - 1) // 64
        if idx >= firstCycle: return f"cycleC {[-i for i in c]}"
        if idx in charges:
            u, s0, y, t = charges[idx]
            return f"unitC {u} {s0}" if y is None else f"pairC {u} {s0} {y} {t}"
        if len(c) == 1: return f"pinC {x} {s}" if a > 0 else f"forcedC {x} {s}"
        if a > 0: return f"filledC {x}"
        if len(c) == 2:
            b = c[1]
            if a <= -257: return f"conC {(-a - 257) // 2}"
            if a <= -129: return f"bitC {(-a - 129) % 64} {(-a - 129) // 64} {((b - 257) % 12) // 2}"
            y = (-b - 1) % 64
            if x == y: return f"sepC {x}"
            raise ValueError(c)
        tag = "upC" if c[1] < 0 else "lowC"
        return f"{tag} {x} {s} {[(abs(z) - 1) % 64 for z in c[1:] if abs(z) <= 128]}"

    leaf_ref_lines = LEAF_REF.read_text().splitlines()
    wedge_part = "\n".join(leaf_ref_lines[2:562])

    def clean_h5(txt):
        out = []
        raw_lines = txt.splitlines()
        for idx_l, ln in enumerate(raw_lines):
            if ln.startswith("import ") or ln.startswith("#print "):
                continue
            s = ln.strip()
            if s.startswith("set_option ") and not s.endswith(" in"):
                continue
            ln = ln.replace("open Q7.Orbit001247 Higher", "open Wedge")
            ln = ln.replace("open Q7.OrbitH5 Q7.Orbit001247", "open Wedge Q7.OrbitH5")
            ln = ln.replace("open Q7.Orbit001247", "open Wedge")
            ln = ln.replace("open SnakeCut SnakeOneCrossing SnakePairPacking CertH5", "open Wedge CertH5")
            ln = ln.replace("Higher.Sheet", "Wedge.Sheet")
            ln = ln.replace("Higher.close", "Wedge.close")
            ln = ln.replace("xs.filter (near x)", "xs.filter (CertH5.near x)")
            ln = ln.replace("unfold near at edge", "unfold CertH5.near at edge")
            out.append(ln)
        return "\n".join(out)

    zh5_wit = clean_h5((h5_dir / "ZH5Witness.lean").read_text())
    zh5_wit = zh5_wit.replace("  num : Higher.crossings p = 5", "  ne : (p 0).1 ≠ (p 51).1")
    zh5_wit = zh5_wit.replace(
        "theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  have a := Higher.lastSide p (by rw [h.num])\n  exact if_neg (Ne.symm a)",
        "theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  unfold layer; exact if_neg (Ne.symm h.ne)"
    )
    zh5_phys_header = "\n".join([
        wedge_part,
        clean_h5((h5_dir / "ZH5Logic.lean").read_text()),
        clean_h5((h5_dir / "ZH5Geometry.lean").read_text()),
        clean_h5((h5_dir / "ZH5Rules.lean").read_text()),
        zh5_wit,
        clean_h5((h5_dir / "ZH5Degree.lean").read_text()),
        clean_h5((h5_dir / "ZH5Model.lean").read_text()),
    ])
    return C_zh5, clause_call, zh5_phys_header


def clause_to_bits(c: list[int]) -> list[int]:
    return sorted((2 * x if x > 0 else 2 * (-x) + 1) for x in c)


def phys_prefix(ports_str: str, path: list[tuple[int, int]]) -> str:
    base = (
        f"  let edge := fun x y : Fin 6 → Bool =>\n"
        f"    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j\n"
        f"  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),\n"
        f"    (∀ i j, s i = s j → q i = q j → i = j) →\n"
        f"    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔\n"
        f"       i.val+1=j.val ∨ j.val+1=i.val) →\n"
        f"    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →\n"
        f"    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →\n"
        f"  (∀ n ∈ ({ports_str} : List Nat), ∃ i j, s i ≠ s j ∧\n"
        f"    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →"
    )
    lits = []
    for var, val in path:
        col = (var - 1) % 64
        lay = (var - 1) // 64
        bstr = "true" if lay == 0 else "false"
        lits.append(f"seen {col} {bstr}" if val == 1 else f"¬seen {col} {bstr}")
    return base + "\n  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b\n  " + " → ".join(lits) + " → "


def bool_hyp(bank_ref: str, n_bank: int, path: list[tuple[int, int]]) -> str:
    assms = " → ".join(f"f {var} = {'true' if val == 1 else 'false'}" for var, val in path)
    return (
        f"  ∀ f : Nat → Bool,\n"
        f"    (∀ i < {n_bank}, ∃ k, ((Classical.choose {bank_ref}) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →\n"
        f"    {assms} → False"
    )


def emit_zh5_indexed_bank(out_dir: Path, subtrees: list[int], max_leaves_per_sub: int, chunk_steps: int = 3500):
    t0 = time.time()
    C_zh5, clause_call, zh5_phys_header = load_zh5_data()
    rf_header = build_standalone_replay_fast()
    zm = json.loads((COL / "zh5/zh5_4way_map.json").read_text())

    splits = {}
    plan_leaves = {}
    for l in (WORK / "zh5_plan.txt").read_text().splitlines():
        toks = l.split()
        if toks[0] == "SPLIT":
            splits[toks[1]] = int(toks[2])
        elif toks[0] == "LEAF":
            plan_leaves[toks[1]] = (int(toks[2]), int(toks[3]), toks[4:])

    zh5_h_roots = {
        1: ("H2.R1.H1.R1.H1", [(84, 1), (116, 1)]),
        2: ("H2.R1.H1.R1.H2", [(84, 1), (116, 0)]),
        3: ("H2.R1.H2.R1.H1", [(84, 0), (88, 1)]),
        4: ("H2.R1.H2.R1.H2", [(84, 0), (88, 0)]),
    }
    old_to_hk = {}
    for lf in zm["leaves"]:
        suffix = lf["new_target"][len(f"{R1_ROOT}.H3.R1.H"):]
        hk = int(suffix[0])
        old_to_hk[lf["old_id"]] = hk

    sub_roots = {k: set() for k in subtrees}
    sub_leaf_blobs = {k: [] for k in subtrees}
    with open(WORK / "zh5_leaves.bin", "rb") as fp:
        while True:
            hdr = fp.read(4)
            if not hdr:
                break
            id_len = struct.unpack("<I", hdr)[0]
            nid = fp.read(id_len).decode()
            dp = struct.unpack("<I", fp.read(4))[0]
            path = [struct.unpack("<ii", fp.read(8)) for _ in range(dp)]
            n_nodes, sink = struct.unpack("<II", fp.read(8))
            raw = fp.read(n_nodes * 96)
            hk = old_to_hk[nid]
            if hk not in sub_roots:
                continue
            r_cnt = 0
            for idx in range(n_nodes):
                is_r, oid = struct.unpack_from("<II", raw, idx * 96)
                if is_r:
                    sub_roots[hk].add(oid)
                    r_cnt += 1
            sub_leaf_blobs[hk].append((nid, path, n_nodes, sink, n_nodes - r_cnt, raw))

    red_dir = out_dir / "reductions"
    prf_dir = out_dir / "proofs"
    red_dir.mkdir(parents=True, exist_ok=True)
    prf_dir.mkdir(parents=True, exist_ok=True)

    summary = {"donor": "zh5", "subtrees": {}}
    EVEN562 = (1 << 562) // 3
    EVEN_MASK_N = 5

    for hk in subtrees:
        old_sub_root, root_path = zh5_h_roots[hk]
        oids = sorted(sub_roots[hk])
        oid_to_bidx = {oid: i for i, oid in enumerate(oids)}
        n_bank = len(oids)
        clause_bits = [clause_to_bits(C_zh5[oid - 1]) for oid in oids]
        max_lits = max(len(bs) for bs in clause_bits)

        parent_stem = f"{R1_ROOT}.H3.R1"
        parent_ns = parent_stem.replace(".", "_")
        rb_target = f"{parent_stem}.H{hk}.R1"
        rb_ns = rb_target.replace(".", "_")
        bank_name = f"zh5BankH{hk}"
        bank_ref = f"OMA.R_{rb_ns}.{bank_name}"

        bank_fn_expr = build_bank_fn_expr(clause_bits, bits_per_lit=10, max_lits=max_lits, page_size=16)
        bank_thm = build_bank_theorem(bank_name, bank_fn_expr)

        f_conj = " ∧ ".join(f"f {var} = {'true' if val == 1 else 'false'}" for var, val in root_path)
        h1_prop = (
            phys_prefix("[0, 12, 31, 47, 48]", root_path)
            + "∃ f : Nat → Bool,\n"
            + f"    (∀ i < {n_bank}, ∃ k, ((Classical.choose {bank_ref}) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) ∧ {f_conj}"
        )
        h2_prop = bool_hyp(bank_ref, n_bank, root_path)
        assert len(h1_prop) <= 2000, f"ZH5 H{hk} H1 too long: {len(h1_prop)}"
        assert len(h2_prop) <= 2000, f"ZH5 H{hk} H2 too long: {len(h2_prop)}"

        rb_src = (
            f"import OMAReductions.R_{parent_ns}\n"
            f"import Mathlib\n"
            f"namespace OMA.R_{rb_ns}\n"
            f"{bank_thm}"
            f"def H1 : Prop :=\n{h1_prop}\n"
            f"def H2 : Prop :=\n{h2_prop}\n"
            f"theorem main : H1 → H2 → OMA.R_{parent_ns}.H{hk} := by\n"
            f"  intro h1 h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1\n"
            f"  obtain ⟨fn, hf, hb0, hb1⟩ := h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1\n"
            f"  exact h2 fn hf hb0 hb1\n"
            f"end OMA.R_{rb_ns}\n"
        )
        rb_bytes = rb_src.encode()
        assert len(rb_bytes) <= 500000, f"RootBank too big: {len(rb_bytes)}"
        (red_dir / f"{rb_target}.lean").write_bytes(rb_bytes)

        page_size = 64
        n_pages = (n_bank + page_size - 1) // page_size
        page_lemmas = []
        for p in range(n_pages):
            lo = p * page_size
            hi = min(n_bank, lo + page_size)
            cnt = hi - lo
            arms = [f"  | {k} => exact (m.{clause_call(oids[lo + k] - 1)} (by decide))" for k in range(cnt)]
            page_lemmas.append(
                f"set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in\n"
                f"theorem pg{p} {{f : Nat → Bool}} (m : CertH5.Model f) (i : Nat) (hlo : {lo} ≤ i) (hhi : i < {hi}) :\n"
                f"    CertH5.Valid f (bankFn i) := by\n"
                f"  have h_eq : i = {lo} + (i - {lo}) := by omega\n"
                f"  rw [h_eq]\n"
                f"  match h_k : i - {lo} with\n"
                + "\n".join(arms)
                + f"\n  | _ + {cnt} => omega"
            )

        def dispatch_tree(lo_p: int, hi_p: int, indent: str = "  ") -> str:
            if lo_p + 1 == hi_p:
                return f"{indent}exact pg{lo_p} m i (by omega) (by omega)"
            mid_p = (lo_p + hi_p) // 2
            mid_i = mid_p * page_size
            return (
                f"{indent}by_cases h{mid_p} : i < {mid_i}\n"
                f"{indent}·\n{dispatch_tree(lo_p, mid_p, indent + '  ')}\n"
                f"{indent}·\n{dispatch_tree(mid_p, hi_p, indent + '  ')}"
            )

        bp_lines = []
        for idx_p, (var, val) in enumerate(root_path):
            col = (var - 1) % 64
            lay = (var - 1) // 64
            if val == 1:
                bp_lines.append(
                    f"  have hb{idx_p} : assign p {var} = true := by\n"
                    f"    change assign p (slot {col} {lay}) = true\n"
                    f"    rw [Q7.OrbitH5.cell (p:=p) (by decide) (by decide)]\n"
                    f"    obtain ⟨i, hq, hs⟩ := j{idx_p}\n"
                    f"    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; dsimp only [p]; by_cases h1 : s i = s 0 <;> simp [h1] at hs ⊢⟩"
                )
            else:
                bp_lines.append(
                    f"  have hb{idx_p} : assign p {var} = false := by\n"
                    f"    change assign p (slot {col} {lay}) = false\n"
                    f"    rw [Bool.eq_false_iff]; intro htr\n"
                    f"    rw [Q7.OrbitH5.cell (p:=p) (by decide) (by decide)] at htr\n"
                    f"    obtain ⟨i, hq, hl⟩ := htr\n"
                    f"    apply j{idx_p}\n"
                    f"    exact ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; dsimp only [p] at hl; by_cases h1 : s i = s 0 <;> simp [h1] at hl ⊢⟩"
                )

        h1_target = f"{rb_target}.H1"
        pg_joined = "\n\n".join(page_lemmas)
        bp_joined = "\n".join(bp_lines)
        disp = dispatch_tree(0, n_pages)
        h1_src = (
            f"import OMAReductions.R_{rb_ns}\nimport Mathlib\n\n"
            f"{zh5_phys_header}\n\n"
            f"namespace ZH5BankH{hk}Proof\nopen Wedge CertH5 Q7.OrbitH5\n\n"
            f"def bankFn : Nat → Nat :=\n  {bank_fn_expr}\n\n"
            "theorem coord (q : Word 6) (x : Nat) (b : x < 64) :\n"
            "    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by\n"
            "  constructor\n  · intro e; funext i; rw [← e, pack_bit]\n"
            "  intro e; obtain ⟨v, h⟩ := recover x b; rw [← h] at e ⊢; simp only [pack_bit] at e; rw [e]\n\n"
            "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
            f"{pg_joined}\n\n"
            "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
            f"theorem allBank {{f : Nat → Bool}} (m : CertH5.Model f) (i : Nat) (hi : i < {n_bank}) :\n"
            "    CertH5.Valid f (bankFn i) := by\n"
            f"{disp}\n\n"
            f"end ZH5BankH{hk}Proof\n\n"
            f"open Wedge CertH5 Q7.OrbitH5 ZH5BankH{hk}Proof\n\n"
            "set_option maxHeartbeats 4000000 in\n"
            f"theorem OMA.solution : OMA.R_{rb_ns}.H1 := by\n"
            "  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1\n"
            "  let p : Wedge.Path := fun i => (s i, q i)\n"
            "  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩\n"
            "  obtain ⟨w, d, h⟩ := projection p g\n"
            "  have cnt : jumps (List.ofFn s) = 5 := by\n    rw [sh]; simp only [List.append_assoc, jumpsRun, stepRun, lastRun]; decide\n"
            "  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by\n"
            "    rw [List.ofFn_succ, jumps]; apply congrArg (changes (s 0)); unfold tailSides; apply congrArg List.ofFn; funext i; apply congrArg s; exact Fin.ext (by simp)\n"
            "  rw [← eq, cnt] at h\n"
            "  have ne : (p 0).1 ≠ (p 51).1 := by\n"
            "    have i := congrArg List.head? sh; have j := congrArg List.getLast? sh\n"
            "    rw [List.ofFn_succ] at i; rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j\n"
            "    simp [List.replicate_succ] at i; simp [List.getLast?_append] at j; simp [p, i, j]\n"
            "  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by\n"
            "    have lt : x < 64 := by simp [CertH5.ports] at hx; omega\n"
            "    exact (h.ports x).mp (Carries.port (has x hx) lt h)\n"
            "  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)\n"
            "  have nd : CertH5.ports.Nodup := by decide\n"
            "  have r : d ⊆ CertH5.ports := by\n"
            "    intro x hx; apply Classical.byContradiction; intro out\n"
            "    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)\n"
            "    rw [h.size] at a; exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a\n"
            "  have sh5 : Sheet p 5 w CertH5.ports := ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩\n"
            "  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩\n"
            "  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))\n"
            f"  have hbank_eq : Classical.choose {bank_ref} = bankFn := Classical.choose_spec {bank_ref}\n"
            f"{bp_joined}\n"
            "  refine ⟨assign p, ?_, hb0, hb1⟩\n  intro i hi\n  rw [hbank_eq]\n  exact allBank m i hi\n"
        )
        h1_bytes = h1_src.encode()
        assert len(h1_bytes) <= 500000, f"H1 proof too big: {len(h1_bytes)}"
        (prf_dir / f"{h1_target}.lean").write_bytes(h1_bytes)

        bool_reds = []
        bool_leaf_map = {}

        def emit_bool_node(old_id: str, new_target: str, p_mod: str, p_field: str, path: list[tuple[int, int]]):
            if old_id in plan_leaves:
                bool_leaf_map[old_id] = (new_target, p_mod, p_field, path)
                return
            v0 = splits[old_id]
            c1, c2 = old_id + ".R1.H1", old_id + ".R1.H2"
            r_target = new_target + ".R1"
            r_mod = "R_" + r_target.replace(".", "_")
            j_names = [f"j{i}" for i in range(len(path))]
            j_str = " " + " ".join(j_names)
            c1_split = c1 in splits
            c2_split = c2 in splits
            if c1_split and c2_split:
                v1, v2 = splits[c1], splits[c2]
                children = [
                    (1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]),
                    (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]),
                    (3, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]),
                    (4, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)]),
                ]
                body = [
                    f"  intro h1 h2 h3 h4 f hf{j_str}",
                    f"  cases bv0 : f {v0}",
                    f"  · cases bv2 : f {v2}",
                    f"    · exact h4 f hf{j_str} bv0 bv2",
                    f"    · exact h3 f hf{j_str} bv0 bv2",
                    f"  · cases bv1 : f {v1}",
                    f"    · exact h2 f hf{j_str} bv0 bv1",
                    f"    · exact h1 f hf{j_str} bv0 bv1",
                ]
            elif c1_split and not c2_split:
                v1 = splits[c1]
                children = [
                    (1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]),
                    (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]),
                    (3, c2, path + [(v0, 0)]),
                ]
                body = [
                    f"  intro h1 h2 h3 f hf{j_str}",
                    f"  cases bv0 : f {v0}",
                    f"  · exact h3 f hf{j_str} bv0",
                    f"  · cases bv1 : f {v1}",
                    f"    · exact h2 f hf{j_str} bv0 bv1",
                    f"    · exact h1 f hf{j_str} bv0 bv1",
                ]
            elif not c1_split and c2_split:
                v2 = splits[c2]
                children = [
                    (1, c1, path + [(v0, 1)]),
                    (2, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]),
                    (3, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)]),
                ]
                body = [
                    f"  intro h1 h2 h3 f hf{j_str}",
                    f"  cases bv0 : f {v0}",
                    f"  · cases bv2 : f {v2}",
                    f"    · exact h3 f hf{j_str} bv0 bv2",
                    f"    · exact h2 f hf{j_str} bv0 bv2",
                    f"  · exact h1 f hf{j_str} bv0",
                ]
            else:
                children = [(1, c1, path + [(v0, 1)]), (2, c2, path + [(v0, 0)])]
                body = [
                    f"  intro h1 h2 f hf{j_str}",
                    f"  cases bv0 : f {v0}",
                    f"  · exact h2 f hf{j_str} bv0",
                    f"  · exact h1 f hf{j_str} bv0",
                ]

            rlines = [f"import OMAReductions.{p_mod}", "import Mathlib", f"namespace OMA.{r_mod}"]
            for idx_c, _, cpath in children:
                hp = bool_hyp(bank_ref, n_bank, cpath)
                assert len(hp) <= 2000, f"Bool H{idx_c} too long: {len(hp)}"
                rlines.append(f"def H{idx_c} : Prop :=")
                rlines.append(hp)
            sig = " → ".join(f"H{idx_c}" for idx_c, _, _ in children) + f" → OMA.{p_mod}.{p_field}"
            rlines.append(f"theorem main : {sig} := by")
            rlines.extend(body)
            rlines.append(f"end OMA.{r_mod}")
            src = "\n".join(rlines) + "\n"
            b = src.encode()
            assert len(b) <= 500000
            (red_dir / f"{r_target}.lean").write_bytes(b)
            bool_reds.append({"target": r_target, "arity": len(children), "bytes": len(b)})
            for idx_c, oc, cpath in children:
                emit_bool_node(oc, f"{r_target}.H{idx_c}", r_mod, f"H{idx_c}", cpath)

        emit_bool_node(old_sub_root, f"{rb_target}.H2", f"R_{rb_ns}", "H2", root_path)

        blobs = sorted(sub_leaf_blobs[hk], key=lambda x: x[4])
        if max_leaves_per_sub > 0 and len(blobs) > max_leaves_per_sub:
            # Pick smallest, median, and a couple in between
            idxs = sorted(set([0, len(blobs)//4, len(blobs)//2, (3*len(blobs))//4, len(blobs)-1]))
            blobs = [blobs[i] for i in idxs[:max_leaves_per_sub]]

        emitted_leaves = []
        for nid, path, n_nodes, sink, n_steps, raw in blobs:
            new_target, p_mod, p_field, bpath = bool_leaf_map[nid]
            assert [tuple(x) for x in path] == bpath
            roots = []
            steps = []
            for idx in range(n_nodes):
                is_r, oid, a, b, k = struct.unpack_from("<IIIII", raw, idx * 96)
                ws = struct.unpack_from("<9Q", raw, idx * 96 + 24)
                m = 0
                for wi in range(8, -1, -1):
                    m = (m << 64) | ws[wi]
                if is_r:
                    roots.append((idx, oid_to_bidx[oid], m))
                else:
                    steps.append((idx, a, b, k, m))

            chosen_cs = chunk_steps
            for cs_try in [chunk_steps, 5000, 7000, 10000, 0]:
                idx4_tree, chunks, depth, final_mask, max_slot = compile_single_leaf_store4_chunked(
                    roots, steps, EVEN562, chunk_steps=cs_try
                )
                chunk_defs = []
                step_calls = []
                n_words = 0
                for ci, (ctoks, clist) in enumerate(chunks):
                    pexpr, nw = encode_store4_prog(ctoks)
                    n_words += nw
                    chunk_defs.append(f"set_option maxRecDepth 65536 in\ndef p{ci} : Prog := {pexpr}")
                    if ci < len(chunks) - 1:
                        carry_str = "[" + ", ".join(f"({s}, {hex(m)})" for s, m in clist) + "]"
                        chunk_defs.append(f"set_option maxRecDepth 65536 in\ndef a{ci} : List (Nat × Nat) := {carry_str}")
                        chunk_defs.append(f"def s{ci+1} : Store4 := carry4 {depth} s{ci} a{ci}")
                        chunk_defs.append(
                            "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 200000000 in\n"
                            f"theorem ok{ci} : fits4 (runProg {depth} (evenMask {EVEN_MASK_N}) (s{ci}, get4 s{ci} 0) p{ci}).1 a{ci} = true := by decide +kernel\n"
                            f"theorem step{ci} {{f : Nat → Bool}} (h : Good4 f s{ci}) : Good4 f s{ci+1} := splice4 h ok{ci}"
                        )
                        step_calls.append(f"  have hs{ci+1} := step{ci} hs{ci}")
                last_ci = len(chunks) - 1
                chunk_defs.append(
                    "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 200000000 in\n"
                    f"theorem bank_eval_ok : (runProg {depth} (evenMask {EVEN_MASK_N}) (s{last_ci}, get4 s{last_ci} 0) p{last_ci}).2 = {final_mask} := by decide +kernel"
                )
                chunk_block = "\n\n".join(chunk_defs)
                step_block = ("\n".join(step_calls) + "\n") if step_calls else ""
                chosen_cs = cs_try
                if len(chunk_block) + len(bank_fn_expr) + len(rf_header) + len(idx4_expr_str(idx4_tree)) < 485000 or cs_try == 0:
                    break

            path_map = {var: (val, ip) for ip, (var, val) in enumerate(bpath)}
            final_bits = []
            tmp_m = final_mask
            bit = 0
            while tmp_m:
                if tmp_m & 1:
                    var = bit // 2
                    pol = bit % 2
                    val, ip = path_map[var]
                    assert (pol == 0 and val == 0) or (pol == 1 and val == 1), f"polarity mismatch at {nid}"
                    final_bits.append((bit, var, val, ip))
                tmp_m >>= 1
                bit += 1

            j_names = [f"j{i}" for i in range(len(bpath))]
            j_intro = " " + " ".join(j_names)
            if final_mask == 0:
                finish_body = "  obtain ⟨k, hk, _⟩ := res\n  simp at hk"
            else:
                top_bit = final_mask.bit_length()
                disj = " ∨ ".join(f"z.val = {bt}" for bt, _, _, _ in final_bits)
                if len(final_bits) == 1:
                    _, _, _, ip0 = final_bits[0]
                    close_tac = f"  rw [hc] at hok; exact Bool.noConfusion (j{ip0}.symm.trans hok)"
                else:
                    cases_pat = " | ".join(f"h{i}" for i in range(len(final_bits)))
                    branches = "\n".join(
                        f"  · rw [h{i}] at hok; exact Bool.noConfusion (j{ip}.symm.trans hok)"
                        for i, (_, _, _, ip) in enumerate(final_bits)
                    )
                    close_tac = f"  rcases hc with {cases_pat}\n{branches}"
                finish_body = (
                    "  obtain ⟨k, hk, hok⟩ := res\n"
                    f"  have hlo : k < {top_bit} := by\n"
                    "    by_contra! hge\n"
                    f"    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show {final_mask} < 2^{top_bit} by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk\n"
                    "    contradiction\n"
                    f"  have hc := (show ∀ z : Fin {top_bit}, ({final_mask} : Nat).testBit z.val = true → {disj} by decide +kernel) ⟨k, hlo⟩ hk\n  dsimp only at hc\n"
                    f"{close_tac}"
                )

            leaf_src = (
                f"import OMAReductions.{p_mod}\nimport Mathlib\n\n"
                f"{rf_header}\n\n"
                "namespace ZH5BoolLeaf\nopen ReplayFast\n\n"
                "def pg := ReplayFast.packedGroup\n"
                "def q := ReplayFast.Prog.seq\n\n"
                f"def bankFn : Nat → Nat :=\n  {bank_fn_expr}\n\n"
                f"set_option maxRecDepth 65536 in\ndef idxTree : Idx4 := {idx4_expr_str(idx4_tree)}\n\n"
                "def s0 : Store4 := build4 bankFn idxTree\n\n"
                f"set_option maxRecDepth 65536 in\ntheorem idx_ok : allLt {n_bank} idxTree = true := by decide +kernel\n\n"
                f"{chunk_block}\n\n"
                "end ZH5BoolLeaf\n\n"
                "open ReplayFast ZH5BoolLeaf\n\n"
                "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 200000000 in\n"
                f"theorem OMA.solution : OMA.{p_mod}.{p_field} := by\n"
                f"  intro f hf{j_intro}\n"
                f"  have hb : Classical.choose {bank_ref} = bankFn := Classical.choose_spec {bank_ref}\n"
                "  have hs0 : Good4 f s0 := by\n    unfold s0\n    rw [← hb]\n    exact good4_build4 hf idxTree idx_ok\n"
                f"{step_block}"
                f"  have res : Sat f {final_mask} := finish_target {depth} {EVEN_MASK_N} hs{last_ci} p{last_ci} bank_eval_ok\n"
                f"{finish_body}\n"
            )
            lb = leaf_src.encode()
            assert len(lb) <= 500000, f"Bool leaf too big: {new_target} = {len(lb)}"
            (prf_dir / f"{new_target}.lean").write_bytes(lb)
            emitted_leaves.append({
                "target": new_target, "old_id": nid, "bytes": len(lb),
                "roots": len(roots), "steps": len(steps), "depth": depth,
                "max_slot": max_slot, "words": n_words, "final_mask_bits": len(final_bits),
            })

        summary["subtrees"][f"H{hk}"] = {
            "rootbank_target": rb_target,
            "rootbank_bytes": len(rb_bytes),
            "h1_target": h1_target,
            "h1_bytes": len(h1_bytes),
            "n_bank": n_bank,
            "n_pages": n_pages,
            "bool_reductions_emitted": len(bool_reds),
            "bool_leaves_emitted": len(emitted_leaves),
            "sample_leaves": emitted_leaves[:5],
        }
        print(f"[ZH5 H{hk}] RootBank={len(rb_bytes)}B, H1={len(h1_bytes)}B, n_bank={n_bank}, bool_reds={len(bool_reds)}, bool_leaves={len(emitted_leaves)}")

    (out_dir / "ZH5_INDEXED_BANK_SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Done ZH5 in {time.time() - t0:.2f}s -> {out_dir}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--donor", choices=["zh5"], default="zh5")
    ap.add_argument("--subtrees", default="1,2,3,4")
    ap.add_argument("--max-leaves", type=int, default=5)
    ap.add_argument("--chunk-steps", type=int, default=3500)
    ap.add_argument("--out-dir", type=Path, default=COL / "indexed_bank" / "zh5")
    args = ap.parse_args()
    subs = [int(x) for x in args.subtrees.split(",") if x.strip()]
    emit_zh5_indexed_bank(args.out_dir, subs, args.max_leaves, chunk_steps=args.chunk_steps)
