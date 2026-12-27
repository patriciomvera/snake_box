#!/usr/bin/env python3
"""
Compact Whole-Root Emitter for remaining vseven_delivery214 (C7.H1.H2).
- Collapses any completely pending subtree X (0 accepted descendants, 0 Kai-queued reductions)
  into ONE single OMA proof file proofs/<target(X)>.lean (<= 500 KB).
- Deduplicates the shared ~76 KB VReach/Orbit/Replay header + ReplayFast + unified s0/link ONCE.
- Remaps every existing verified PKG leaf's exact resolution DAG onto s0_union (ZERO new SAT search!)
  and packs its Store4 token stream using ReplayFast.packedGroup (--max-depth 6).
- Uses a 10-line peel lemma for instant O(1) contradiction on each branch (no duplicate block27).
"""
import argparse, fcntl, hashlib, json, os, re, shutil, subprocess, sys, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
LOCK_FILE = "/tmp/q7_lean_slot.lock"

sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_delivery_work")
from generate_c7_splits import read_bits, combine

bsrc = (W / "build_vseven_21433121_store4.py").read_text()
m_rf = re.search(r'replay_fast_block = """(.*?)"""', bsrc, re.S)
assert m_rf
REPLAY_FAST_BLOCK = m_rf.group(1)

PACKED_GROUP_CODE = """
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))
"""
REPLAY_FAST_WITH_PACKED = REPLAY_FAST_BLOCK.replace("end ReplayFast", PACKED_GROUP_CODE + "\nend ReplayFast", 1)

PEEL_HELPER = """
private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm
"""

even_mask = ((1 << 7132) - 1) // 3
def res_py(x, y):
    m = (x & (y >> 1)) & even_mask
    if m != 0:
        p = m ^ (m & (m - 1))
        return (x ^ p) | (y ^ (p * 2))
    m2 = ((x >> 1) & y) & even_mask
    if m2 != 0:
        p = m2 ^ (m2 & (m2 - 1))
        return (y ^ p) | (x ^ (p * 2))
    return x | y

def parse_store_tree_raw(expr):
    """Parse Store tree preserving exact leaf code ('leaf', v) or ('tip', v)."""
    toks = re.findall(r'\(|\)|\.fork|\.tip|leaf|\d+', expr)
    pos = [0]
    def parse():
        t = toks[pos[0]]
        if t == '(':
            pos[0] += 1; r = parse(); assert toks[pos[0]] == ')'; pos[0] += 1; return r
        elif t == '.fork':
            pos[0] += 1; return ('fork', parse(), parse())
        elif t == 'leaf':
            pos[0] += 1; v = int(toks[pos[0]]); pos[0] += 1
            return ('leaf', v, read_bits(7128, v))
        elif t == '.tip':
            pos[0] += 1; v = int(toks[pos[0]]); pos[0] += 1
            return ('tip', v, v)
        else:
            raise ValueError(f"Unexpected token {t}")
    return parse()

def parse_pair_tree(body):
    """Parse nested ⟨a, b⟩ pair tree into matching binary tree of leaf proof expressions."""
    s = body.strip()
    if not s.startswith('⟨'):
        return ('term', s)
    assert s.endswith('⟩')
    inner = s[1:-1]
    depth_a = depth_p = depth_b = 0
    split_idx = -1
    for i, ch in enumerate(inner):
        if ch == '⟨': depth_a += 1
        elif ch == '⟩': depth_a -= 1
        elif ch == '(': depth_p += 1
        elif ch == ')': depth_p -= 1
        elif ch == '[': depth_b += 1
        elif ch == ']': depth_b -= 1
        elif ch == ',' and depth_a == 0 and depth_p == 0 and depth_b == 0:
            split_idx = i
            break
    assert split_idx != -1, f"Could not split pair: {s[:80]}"
    return ('pair', parse_pair_tree(inner[:split_idx]), parse_pair_tree(inner[split_idx+1:]))

def extract_leaf_clauses_and_proofs(txt: str) -> dict:
    """Return dict: (kind, raw_v, bits_val) -> proof_term_str from all b* theorems (or link directly)."""
    mapping = {}
    # Match theorem b<tag> ... : Claims (plus t p d) (<store>) := body_line
    # Also handle small leaves where theorem link directly has the proof terms!
    for m in re.finditer(r'theorem (b[A-Za-z0-9_]*|link) \{p : Path\}.*?: Claims \(plus t p d\) (.*?) :=\s*\n\s*(.*)', txt):
        name, store_expr, body = m.group(1), m.group(2).strip(), m.group(3).strip()
        if name == 'link' and 'b' in body and 'h ori sub fit' in body:
            continue
        if store_expr == 's0':
            m_s0 = re.search(r'def s0 : Store := (.*)', txt)
            store_expr = m_s0.group(1).strip()
        st = parse_store_tree_raw(store_expr)
        pt = parse_pair_tree(body)
        def walk(sn, pn):
            if sn[0] == 'fork':
                assert pn[0] == 'pair', f"Mismatch in {name}: fork vs {pn[0]}"
                walk(sn[1], pn[1])
                walk(sn[2], pn[2])
            else:
                assert pn[0] == 'term', f"Mismatch in {name}: leaf vs {pn[0]}"
                mapping[(sn[0], sn[1], sn[2])] = pn[1]
        walk(st, pt)
    return mapping

def get_tree_node(tree, i):
    while tree[0] == 'fork':
        tree = tree[1] if (i % 2 == 0) else tree[2]
        i //= 2
    return tree

def extract_leaf_dag(txt: str):
    """Extract live resolution DAG, target_val, and used root clause keys from an existing PKG leaf."""
    m_s0 = re.search(r'def s0 : Store := (.*)', txt)
    tree = parse_store_tree_raw(m_s0.group(1).strip())
    oks = re.findall(r'theorem ok(\d+) : fits \(run (\d+) s\d+ (\d+) \(Replay\.Compact\.unpack \d+ \d+ (\d+)\)\)', txt)
    m_last = re.search(r'theorem last .* : (?:Replay\.)?Sat f (\d+)', txt)
    target_val = int(m_last.group(1))

    vals = {}
    root_keys_by_idx = {}
    def get_v(i):
        if i in vals: return vals[i]
        nd = get_tree_node(tree, i)
        root_keys_by_idx[i] = nd
        return nd[2]

    dag = []
    if oks:
        for ok_idx, n_s, idx_s, code_s in oks:
            n = int(n_s); idx = int(idx_s); c = int(code_s)
            for k in range(n):
                i = idx + k; tag = c % 4
                if tag == 0: a, b = i - 1, (c // 4) % 32768; c //= 131072
                elif tag == 1: a, b = (c // 4) % 32768, i - 1; c //= 131072
                else: w = (c // 4) % 1073741824; a, b = w % 32768, w // 32768; c //= 4294967296
                va, vb = get_v(a), get_v(b)
                vc = combine(va, vb)
                assert vc == res_py(va, vb)
                vals[i] = vc
                dag.append((i, a, b, vc))
        goal_id = next(nid for nid, a, b, vc in reversed(dag) if vc == target_val)
        dag_map = {nid: (a, b, vc) for nid, a, b, vc in dag}
        live = set()
        stack = [goal_id]
        while stack:
            u = stack.pop()
            if u in live or u not in dag_map: continue
            live.add(u)
            a, b, _ = dag_map[u]
            stack.append(a); stack.append(b)
        live_dag = [(nid, a, b, vc) for nid, a, b, vc in dag if nid in live]
        used_roots = set()
        for _, a, b, _ in live_dag:
            if a not in dag_map: used_roots.add(root_keys_by_idx[a])
            if b not in dag_map: used_roots.add(root_keys_by_idx[b])
        return live_dag, goal_id, target_val, root_keys_by_idx, dag_map, used_roots
    else:
        # 0-step leaf: target_val is already at slot 0 of s0!
        nd0 = get_tree_node(tree, 0)
        assert nd0[2] == target_val
        root_keys_by_idx[0] = nd0
        return [], 0, target_val, root_keys_by_idx, {}, {nd0}

def parse_hyps_from_reduction_text(red_txt: str, hk: str):
    """Parse the trailing occupancy hypotheses from def H<hk> : Prop := ... in a reduction file."""
    m = re.search(rf'def H{hk} : Prop :=(.*?)(?=\ndef H|\ntheorem main)', red_txt, re.S)
    assert m, f"Could not find def H{hk}"
    body = m.group(1)
    # Find all ((∃ i,(z i).2.val=V ∧ (z i).1=(z 0).1) ↔ True|False) or ≠
    hyps = []
    for hm in re.finditer(r'\(\(∃ i,\(z i\)\.2\.val=(\d+) ∧ \(z i\)\.1(=|≠)\(z 0\)\.1\) ↔ (True|False)\)', body):
        v = int(hm.group(1))
        layer = 0 if hm.group(2) == '=' else 1
        val = (hm.group(3) == 'True')
        slot = (v + 1) if layer == 0 else (65 + v)
        hyps.append((slot, v, layer, val))
    return hyps

def build_balanced_store(items):
    """Build balanced Store binary tree placing items[i] at index i (LSB-first routing)."""
    # For Store.get: i%2==0 -> left, i%2==1 -> right, i//2.
    # So split by parity of index!
    if len(items) == 1:
        return items[0]
    evens = items[0::2]
    odds = items[1::2]
    return ('fork', build_balanced_store(evens), build_balanced_store(odds))

def store_expr_str(node):
    if node[0] == 'fork':
        return f"(.fork {store_expr_str(node[1])} {store_expr_str(node[2])})"
    kind, raw_v, _ = node
    return f"(leaf {raw_v})" if kind == 'leaf' else f"(.tip {raw_v})"

def proof_tree_str(node, proof_map):
    if node[0] == 'fork':
        return f"⟨{proof_tree_str(node[1], proof_map)},{proof_tree_str(node[2], proof_map)}⟩"
    return proof_map[node]

def encode_packed_prog(toks, max_depth=6):
    for idx_t, t in enumerate(toks):
        assert 0 <= t < 32768, f"15-bit token overflow at {idx_t}: {t}"
        assert (t >> 2) < 8192, f"slot index >= 8192 at {idx_t}: {t >> 2}"
    MASK = (1 << 60) - 1
    words = []
    for i in range(0, len(toks), 4):
        w = 0
        for j in range(4):
            if i + j < len(toks): w |= (toks[i + j] << (15 * j))
        words.append(w)
    while len(words) % 4 != 0: words.append(0)
    groups = []
    i = 0
    while i < len(words):
        leaves = min(1 << max_depth, 1 << (((len(words) - i) // 4).bit_length() - 1))
        count = leaves * 4
        n = sum(words[i + j] << (60 * j) for j in range(count))
        d = leaves.bit_length() - 1
        groups.append(f"(ReplayFast.packedGroup {d} 0x{n:x})")
        z = n
        for j_chk in range(count):
            assert (z & MASK) == words[i + j_chk], "packedGroup word roundtrip mismatch"
            z >>= 60
        assert z == 0, "packedGroup high bits non-zero"
        i += count
    decoded_toks = [(w >> (15 * j)) & 0x7FFF for w in words for j in range(4)]
    assert decoded_toks[:len(toks)] == list(toks) and all(t == 0 for t in decoded_toks[len(toks):]), "token roundtrip mismatch"
    def join(xs):
        if len(xs) == 1: return xs[0]
        mid = len(xs) // 2
        return f"(q {join(xs[:mid])} {join(xs[mid:])})"
    return join(groups), len(words)

def emit_compact_root(root_key: str, cases: dict, out_path: Path) -> dict:
    # Find all leaves under root_key
    leaf_keys = sorted([k for k in cases if k.startswith(root_key) and cases[k]["subgoals"] == 0])
    assert len(leaf_keys) >= 2, f"{root_key} has only {len(leaf_keys)} leaves"

    # Extract shared header from first leaf
    txt0 = (PKG / cases[leaf_keys[0]]["file"]).read_text()
    idx_reuse0 = txt0.index("namespace Q7.VReach.Reuse")
    ns_line = txt0[idx_reuse0:].splitlines()[0]
    ns_name = ns_line.split()[1]  # e.g. Q7.VReach.Reuse27
    # Replace import with root_key's parent reduction!
    root_target = cases[root_key]["target"]
    parent_target, hk = root_target.rsplit(".H", 1)
    parent_mod = "R_" + parent_target.replace(".", "_")
    prefix_lines = txt0[:idx_reuse0].splitlines()
    assert prefix_lines[0].startswith("import OMAReductions.")
    prefix_lines[0] = f"import OMAReductions.{parent_mod}"
    header = "\n".join(prefix_lines) + "\n" + REPLAY_FAST_WITH_PACKED + "\n" + PEEL_HELPER + "\n"

    # Extract all leaves' DAGs, used roots, and proof maps
    global_proof_map = {}
    all_used_roots = set()
    leaf_data = {}
    for lk in leaf_keys:
        ltxt = (PKG / cases[lk]["file"]).read_text()
        pmap = extract_leaf_clauses_and_proofs(ltxt)
        global_proof_map.update(pmap)
        live_dag, goal_id, target_val, root_keys_by_idx, dag_map, used_roots = extract_leaf_dag(ltxt)
        all_used_roots.update(used_roots)
        leaf_data[lk] = (live_dag, goal_id, target_val, root_keys_by_idx, dag_map)

    # Build unified s0_union
    union_list = sorted(all_used_roots, key=lambda x: (x[0], x[1]))
    root_to_gslot = {nd: i for i, nd in enumerate(union_list)}
    U = len(union_list)
    s0_tree = build_balanced_store(union_list)

    # Verify routing of s0_tree
    for i, nd in enumerate(union_list):
        assert get_tree_node(s0_tree, i) == nd

    # Chunk link proofs into subtrees of depth 5 (so each theorem b<tag> has <= ~32 clauses)
    b_theorems = []
    def emit_link_node(node, tag, depth):
        if depth == 0 or node[0] != 'fork':
            th_name = f"b{tag}"
            se = store_expr_str(node)
            pe = proof_tree_str(node, global_proof_map)
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\nprivate theorem {th_name} {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) "
                f"(sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : "
                f"Claims (plus t p d) {se} :=\n  {pe}"
            )
            return f"({th_name} h ori sub fit)"
        l_ref = emit_link_node(node[1], tag + "L", depth - 1)
        r_ref = emit_link_node(node[2], tag + "R", depth - 1)
        return f"⟨{l_ref},{r_ref}⟩"

    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    link_body = emit_link_node(s0_tree, "", chunk_depth)
    s0_str = store_expr_str(s0_tree)

    # Compile each leaf's packedGroup program onto s0_union
    total_live_steps = 0
    total_words = 0
    max_sl_overall = U
    prog_defs = []

    for j, lk in enumerate(leaf_keys):
        live_dag, goal_id, target_val, root_keys_by_idx, dag_map = leaf_data[lk]
        if not live_dag:
            # 0-step leaf: just LOAD root slot of goal_id
            gslot = root_to_gslot[root_keys_by_idx[goal_id]]
            toks = [(gslot << 2) | 1]
            max_sl = U
            assert union_list[gslot][2] == target_val
        else:
            use_cnt = {}; last_use = {}
            def map_id(u):
                return ("R", root_to_gslot[root_keys_by_idx[u]]) if u not in dag_map else ("D", u)
            for step_i, (nid, a, b, _) in enumerate(live_dag):
                ma, mb = map_id(a), map_id(b)
                use_cnt[ma] = use_cnt.get(ma, 0) + 1
                use_cnt[mb] = use_cnt.get(mb, 0) + 1
                last_use[ma] = step_i
                last_use[mb] = step_i

            id_to_slot = {("R", i): i for i in range(U)}
            sim_store = {i: union_list[i][2] for i in range(U)}
            nxt = U
            free_s = []
            max_sl = U
            cur_acc_id = ("R", 0)
            sim_acc = sim_store[0]
            toks = []

            for step_i, (nid, a, b, vc) in enumerate(live_dag):
                ma, mb = map_id(a), map_id(b)
                mn = ("D", nid)
                if ma == cur_acc_id and mb in id_to_slot:
                    sb = id_to_slot[mb]
                    toks.append((sb << 2) | 2)
                    sim_acc = res_py(sim_acc, sim_store[sb])
                elif mb == cur_acc_id and ma in id_to_slot:
                    sa = id_to_slot[ma]
                    toks.append((sa << 2) | 2)
                    sim_acc = res_py(sim_acc, sim_store[sa])
                else:
                    sa, sb = id_to_slot[ma], id_to_slot[mb]
                    toks.append((sa << 2) | 1)
                    toks.append((sb << 2) | 2)
                    sim_acc = res_py(sim_store[sa], sim_store[sb])
                assert sim_acc == vc
                cur_acc_id = mn
                for mx in set([ma, mb]):
                    if last_use.get(mx, -1) == step_i and mx in id_to_slot and mx[0] == "D":
                        free_s.append(id_to_slot.pop(mx))
                need_put = False
                if nid != goal_id:
                    if use_cnt.get(mn, 0) > 1:
                        need_put = True
                    elif step_i + 1 < len(live_dag):
                        na, nb = map_id(live_dag[step_i + 1][1]), map_id(live_dag[step_i + 1][2])
                        if na != mn and nb != mn:
                            need_put = True
                if need_put:
                    dst = free_s.pop() if free_s else nxt
                    if dst == nxt: nxt += 1
                    if nxt > max_sl: max_sl = nxt
                    id_to_slot[mn] = dst
                    sim_store[dst] = sim_acc
                    toks.append((dst << 2) | 3)
            assert sim_acc == target_val
        if max_sl > max_sl_overall: max_sl_overall = max_sl
        assert max_sl <= 8192, f"max_sl={max_sl} exceeds 15-bit token slot cap 8192"
        depth = 6 if max_sl <= 4096 else 7
        expr, nw = encode_packed_prog(toks, max_depth=6)
        total_live_steps += len(live_dag)
        total_words += nw
        prog_defs.append((j, lk, depth, expr, target_val))

    # Build Reuse namespace
    reuse_lines = [
        f"namespace {ns_name}",
        "open CertV Q7.Orbit001247 Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)",
    ]
    reuse_lines.extend(b_theorems)
    reuse_lines.append(f"def s0 : Store := {s0_str}")
    reuse_lines.append(
        f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem link {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) "
        f"(sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : "
        f"Claims (plus t p d) s0 :=\n  {link_body}"
    )
    reuse_lines.append("private abbrev q := ReplayFast.Prog.seq")
    reuse_lines.append("set_option maxRecDepth 65536 in")
    reuse_lines.append("private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0")

    for j, lk, depth, expr, target_val in prog_defs:
        reuse_lines.append(f"set_option maxRecDepth 65536 in\nprivate def pr_{j} : ReplayFast.Prog := {expr}")
        reuse_lines.append(
            f"set_option maxRecDepth 524288 in\nset_option maxHeartbeats 2000000000 in\n"
            f"private theorem ok_{j} : (ReplayFast.runProg {depth} (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_{j}).2 = 0x{target_val:x} := by rfl"
        )
        reuse_lines.append(
            f"theorem last_{j} (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x{target_val:x} :=\n"
            f"  ReplayFast.finish_target {depth} 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_{j} ok_{j}"
        )
    reuse_lines.append(f"end {ns_name}")

    # Build OMA.solution with exact recursive by_cases tree mirroring intermediate reductions under root_key!
    parent_key = root_key[:-1]
    parent_red_txt = (PKG / cases[parent_key]["file"]).read_text()
    root_hyps = parse_hyps_from_reduction_text(parent_red_txt, hk)

    # Collect any portPin slots (x in {0,12,21,25,48,60}, s in {0,1}) referenced by leaf tv masks
    pinned_ports = {0, 12, 21, 25, 48, 60}
    needed_pin_slots = set()
    for _, _, _, _, tv in prog_defs:
        for bit in range(tv.bit_length()):
            if (tv >> bit) & 1:
                slot = bit // 2
                if 1 <= slot <= 128:
                    x = (slot - 1) % 64
                    s = (slot - 1) // 64
                    if x in pinned_ports and s in (0, 1):
                        needed_pin_slots.add((slot, x, s))

    sol_lines = [
        "open CertV Q7.Orbit001247 Q7.VReach",
        "private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by",
        "  obtain ⟨i,hi,v⟩ := h",
        "  simp [CertV.pos,Nat.testBit_two_pow] at hi",
        "  subst i",
        "  simpa using v",
        f"theorem OMA.solution : OMA.{parent_mod}.H{hk} := by",
        f"  intro d mem z inj adj ends l holes seen dbl _s _n orient " + " ".join(f"j{i}" for i in range(len(root_hyps))),
        "  have incl : [0,60,12,48,21] ⊆ d := by",
        "    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem",
        "    rcases mem with rfl|rfl <;> decide",
        "  have hp : Physical d l z :=",
        "    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp",
        "      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩",
        "  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by",
        "    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem",
        "    rcases mem with rfl|rfl",
        "    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩",
        "    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩",
        f"  have c0 := {ns_name.split('.')[-1]}.link hp orient incl fit",
    ]

    def emit_slot_proof(indent, slot, v, layer, val, hyp_expr):
        op = "=" if layer == 0 else "≠"
        rhs = "true" if val else "false"
        concl = f"exact eq.mpr ({hyp_expr})" if val else f"exact Bool.eq_false_iff.mpr (fun a => ({hyp_expr}) (eq.mp a))"
        return [
            f"{indent}have b{slot} : plus l z d {slot} = {rhs} := by",
            f"{indent}  rw [plus,if_pos (by decide)]",
            f"{indent}  have eq : total l z d {slot} = true ↔ (∃ i,(z i).2.val={v} ∧ (z i).1{op}(z 0).1) := by",
            f"{indent}    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]",
            f"{indent}    change assign z (slot {v} {layer}) = true ↔ _",
            f"{indent}    rw [cell (p:=z) (by decide) (by decide)]",
            f"{indent}    simp [Seen,col,layer,pack]",
            f"{indent}  {concl}",
        ]

    # Bind root_hyps
    root_slot_set = {slot for (slot, _, _, _) in root_hyps}
    for idx, (slot, v, layer, val) in enumerate(root_hyps):
        he = f"j{idx}.mpr trivial" if val else f"j{idx}.mp"
        sol_lines.extend(emit_slot_proof("  ", slot, v, layer, val, he))
    # Bind needed portPin slots (x in {0,12,21,25,48,60}, always in d via mem)
    pin_known = {}
    for slot, x, s in sorted(needed_pin_slots):
        if slot not in root_slot_set:
            sol_lines.extend([
                f"  have b{slot} : plus l z d {slot} = true := by",
                f"    rw [plus,if_pos (by decide)]",
                f"    have ins : {x} ∈ d := by",
                f"      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem",
                f"      rcases mem with rfl|rfl <;> decide",
                f"    exact unit_pin (f:=total l z d) (x:=slot {x} {s}) (portPin (p:=z) (d:=d) (t:=l) hp {x} {s} ins (by decide))",
            ])
            pin_known[slot] = True

    leaf_idx_map = {lk: j for j, lk in enumerate(leaf_keys)}
    leaf_tv_map = {lk: tv for _, lk, _, _, tv in prog_defs}

    def emit_branch(node_key, indent, known_slots: dict):
        c = cases[node_key]
        if c["subgoals"] == 0:
            j = leaf_idx_map[node_key]
            tv = leaf_tv_map[node_key]
            bits = [bit for bit in range(tv.bit_length()) if (tv >> bit) & 1]
            slots = []
            for bit in bits:
                slot = bit // 2
                assert (slot in known_slots or slot in pin_known), f"Missing slot {slot} in {node_key}"
                if f"b{slot}" not in slots:
                    slots.append(f"b{slot}")
            ks_str = "[" + ",".join(str(b) for b in bits) + "]"
            if len(bits) == 0:
                sol_lines.append(f"{indent}exact peel_all [] _ ({ns_name.split('.')[-1]}.last_{j} (plus l z d) c0) (by intro k hk; cases hk) rfl")
            else:
                rfls = "|".join(["rfl"] * len(bits))
                b_list = ",".join(slots)
                sol_lines.append(
                    f"{indent}exact peel_all {ks_str} _ ({ns_name.split('.')[-1]}.last_{j} (plus l z d) c0) "
                    f"(by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with {rfls} <;> simp [{b_list}]) rfl"
                )
            return
        # Internal reduction: determine the 1 or 2 new split variables from its children H1..Hk
        red_txt = (PKG / c["file"]).read_text()
        child_hyps = {}
        for h_i in range(1, c["subgoals"] + 1):
            ck = f"{node_key}{h_i}"
            hs = parse_hyps_from_reduction_text(red_txt, str(h_i))
            new_hs = [(s, v, lay, val) for (s, v, lay, val) in hs if s not in known_slots]
            child_hyps[ck] = new_hs
        # Order of distinct split vars (1 or 2)
        split_vars = []
        for s, v, lay, _ in child_hyps[f"{node_key}1"]:
            if (s, v, lay) not in split_vars:
                split_vars.append((s, v, lay))
        assert len(split_vars) in (1, 2), f"Unexpected split_vars in {node_key}: {split_vars}"
        # Map assignment tuple -> child_key
        assign_to_ck = {}
        for ck, nhs in child_hyps.items():
            d = {s: val for (s, _, _, val) in nhs}
            tup = tuple(d[s] for (s, _, _) in split_vars)
            assign_to_ck[tup] = ck

        def recurse_vars(vi, ind, cur_known, cur_tup):
            if vi == len(split_vars):
                emit_branch(assign_to_ck[cur_tup], ind, cur_known)
                return
            s, v, lay = split_vars[vi]
            op = "=" if lay == 0 else "≠"
            sol_lines.append(f"{ind}by_cases h_{s} : (∃ i,(z i).2.val={v} ∧ (z i).1{op}(z 0).1)")
            sol_lines.append(f"{ind}·")
            sol_lines.extend(emit_slot_proof(ind + "  ", s, v, lay, True, f"h_{s}"))
            recurse_vars(vi + 1, ind + "  ", {**cur_known, s: True}, cur_tup + (True,))
            sol_lines.append(f"{ind}·")
            sol_lines.extend(emit_slot_proof(ind + "  ", s, v, lay, False, f"h_{s}"))
            recurse_vars(vi + 1, ind + "  ", {**cur_known, s: False}, cur_tup + (False,))

        recurse_vars(0, indent, known_slots, ())

    emit_branch(root_key, "  ", {s: val for (s, _, _, val) in root_hyps})

    full_text = header + "\n".join(reuse_lines) + "\n" + "\n".join(sol_lines) + "\n"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(full_text)
    return {
        "key": root_key,
        "target": root_target,
        "leaves_covered": len(leaf_keys),
        "unique_base_clauses": U,
        "total_live_steps": total_live_steps,
        "total_words": total_words,
        "max_slots": max_sl_overall,
        "bytes": len(full_text.encode("utf-8")),
        "sha256": hashlib.sha256(full_text.encode("utf-8")).hexdigest(),
    }

def verify_compact_root(root_key: str, cand_path: Path, cases: dict) -> dict:
    spec = cases[root_key]
    target = spec["target"]
    rel_file = f"proofs/{target}.lean"
    env = os.environ.copy()
    for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
              "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(k, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, OMA_LINT_MERGED="1", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    tmp = Path(f"/tmp/oma_compact_{root_key}")
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    try:
        oma = tmp / "oma"
        subprocess.check_call(["cp", "-a", str(O), str(oma)])
        for rel in spec.get("inputs", []):
            src = PKG / rel
            if src.exists():
                dst = oma / "reductions" / src.name
                if not dst.exists():
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(src.read_bytes())
        dst = oma / rel_file
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(cand_path.read_bytes())

        lint_json = tmp / "lint.json"
        p_lint = subprocess.run(
            ["bash", "tools/check.sh", rel_file, str(lint_json), "--batch-lint-only"],
            cwd=oma, env=env, capture_output=True, text=True
        )
        if p_lint.returncode != 0:
            return {
                "key": root_key,
                "lint_rc": p_lint.returncode,
                "check_rc": None,
                "wait_lock_sec": 0.0,
                "seconds": 0.0,
                "peak_tree_rss_mib": 0.0,
                "verdict": "lint_failed",
                "reason": (p_lint.stderr or p_lint.stdout)[-400:],
            }

        verdict_json = tmp / "verdict.json"
        check_log = tmp / "check.log"
        t_wait0 = time.time()
        with open(LOCK_FILE, "w") as lf:
            fcntl.flock(lf, fcntl.LOCK_EX)
            wait_sec = round(time.time() - t_wait0, 2)
            t0 = time.time()
            peak = [0]
            with open(check_log, "w") as f:
                p = subprocess.Popen(
                    ["bash", "tools/check.sh", rel_file, str(verdict_json)],
                    cwd=oma, env=env, stdout=f, stderr=subprocess.STDOUT
                )
                stop = threading.Event()
                def sample():
                    while not stop.is_set():
                        try:
                            procs = {}
                            for d in os.listdir("/proc"):
                                if d.isdigit():
                                    try:
                                        s = Path("/proc", d, "stat").read_text()
                                        rest = s[s.rfind(")")+2:].split()
                                        procs[int(d)] = (int(rest[1]), int(rest[21]) * 4096)
                                    except Exception:
                                        pass
                            children = {}
                            for pid, (ppid, rss) in procs.items():
                                children.setdefault(ppid, []).append(pid)
                            stack = [p.pid]
                            total = 0
                            while stack:
                                cur = stack.pop()
                                if cur in procs:
                                    total += procs[cur][1]
                                stack.extend(children.get(cur, []))
                            if total > peak[0]:
                                peak[0] = total
                        except Exception:
                            pass
                        stop.wait(0.25)
                th = threading.Thread(target=sample, daemon=True)
                th.start()
                _, st, _ = os.wait4(p.pid, 0)
                rc = os.waitstatus_to_exitcode(st)
                stop.set()
                th.join()
            sec = round(time.time() - t0, 2)
            fcntl.flock(lf, fcntl.LOCK_UN)

        vd = json.loads(verdict_json.read_text()) if verdict_json.exists() else {}
        verdict = vd.get("verdict", "error")
        reason = vd.get("reason", "")
        res = {
            "key": root_key,
            "lint_rc": p_lint.returncode,
            "check_rc": rc,
            "wait_lock_sec": wait_sec,
            "seconds": sec,
            "peak_tree_rss_mib": round(peak[0] / 1048576, 1),
            "verdict": verdict,
            "reason": reason,
        }
        if rc == 0 and verdict == "accepted":
            vdir = WORK / "compact_214_accepted" / root_key
            vdir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(cand_path, vdir / f"{target}.lean")
            shutil.copy2(lint_json, vdir / "lint.json")
            shutil.copy2(verdict_json, vdir / "verdict.json")
            (vdir / "metrics.json").write_text(json.dumps(res, indent=2) + "\n")
        return res
    finally:
        if tmp.exists():
            shutil.rmtree(tmp, ignore_errors=True)
