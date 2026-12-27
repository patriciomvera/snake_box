import hashlib, json, re, subprocess, tempfile, time
from pathlib import Path

MASK_EVEN = ((1 << 7130) - 1) // 3
REPO = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
CDCL = "/workspace/snake-in-the-box-q7/c7_delivery_work/cdcl_proof"

# ---- Exact Lean Replay / Store bit-level primitives ----

def read_bits(n, v):
    res = 0
    for _ in range(n):
        if v == 0: break
        res |= 1 << (v % 8192)
        v //= 8192
    return res

def encode_bits(mask):
    bits = []
    m = mask
    while m:
        lsb = (m & -m).bit_length() - 1
        bits.append(lsb)
        m &= m - 1
    v = 0
    for b in reversed(bits):
        v = v * 8192 + b
    assert read_bits(max(40, len(bits) + 1), v) == mask
    return v

def pivot(x, y):
    m = (x & (y >> 1)) & MASK_EVEN
    return 0 if m == 0 else (m.bit_length() - 1) // 2

def combine(x, y):
    k = pivot(x, y)
    return (x ^ (1 << (2 * k))) | (y ^ (1 << (2 * k + 1)))

def mask_to_lits(m):
    lits = []
    while m:
        lsb = (m & -m).bit_length() - 1
        lits.append(lsb)
        m &= m - 1
    return lits

def compact_pack(steps):
    t = 0
    for i, a, b in reversed(steps):
        assert 0 <= a < 32768 and 0 <= b < 32768
        if a == i - 1:
            t = 4 * b + 131072 * t
        elif b == i - 1:
            t = 1 + 4 * a + 131072 * t
        else:
            t = 2 + 4 * (a + 32768 * b) + 4294967296 * t
    return t

def compact_unpack(n, i0, c):
    out = []
    i = i0
    for _ in range(n):
        r = c & 3
        if r == 0:
            a, b = i - 1, (c >> 2) & 32767
            c >>= 17
        elif r == 1:
            a, b = (c >> 2) & 32767, i - 1
            c >>= 17
        else:
            w = (c >> 2) & ((1 << 30) - 1)
            a, b = w & 32767, (w >> 15) & 32767
            c >>= 32
        out.append((i, a, b))
        i += 1
    return out

# ---- Store tree parsing & proof term extraction ----

def parse_store_tree(s):
    tokens = re.findall(r'\(|\)|\.fork|leaf|\d+', s)
    pos = 0
    def parse():
        nonlocal pos
        if tokens[pos] == '(':
            pos += 1; node = parse(); assert tokens[pos] == ')'; pos += 1; return node
        elif tokens[pos] == '.fork':
            pos += 1; return ('fork', parse(), parse())
        elif tokens[pos] == 'leaf':
            pos += 1; v = int(tokens[pos]); pos += 1; return ('tip', v)
        raise ValueError(tokens[pos])
    return parse()

def split_pair_expr(s):
    s = s.strip()
    if s.startswith('⟨') and s.endswith('⟩'):
        inner = s[1:-1]
        depth = 0
        for i, ch in enumerate(inner):
            if ch in '⟨([': depth += 1
            elif ch in '⟩)]': depth -= 1
            elif ch == ',' and depth == 0:
                return ('pair', split_pair_expr(inner[:i]), split_pair_expr(inner[i+1:]))
        raise ValueError("No top-level comma in " + s[:80])
    return ('leaf', s)

def zip_tree(store_node, proof_node, out):
    if store_node[0] == 'tip':
        assert proof_node[0] == 'leaf'
        out[store_node[1]] = proof_node[1]
    else:
        assert proof_node[0] == 'pair'
        zip_tree(store_node[1], proof_node[1], out)
        zip_tree(store_node[2], proof_node[2], out)

def extract_leaf_info(text):
    pat = re.compile(r'^theorem (b[LR]*) (\{p : Path\}[^\n]+?) : Claims \(plus t p d\) (\(.+?\)|leaf \d+) :=\n  (.+)$', re.M)
    proof_map = {}
    sig_params = None
    for m in pat.finditer(text):
        if sig_params is None:
            sig_params = m.group(2).strip()
        st = parse_store_tree(m.group(3))
        pr = split_pair_expr(m.group(4))
        zip_tree(st, pr, proof_map)
    assert sig_params is not None

    m_s0 = re.search(r'^def s0 : Store := (.+)$', text, re.M)
    s0_tree = parse_store_tree(m_s0.group(1))
    s0_leaves = []
    def collect(n):
        if n[0] == 'tip': s0_leaves.append(n[1])
        else: collect(n[1]); collect(n[2])
    collect(s0_tree)
    seen_v = set()
    base_vs = []
    base_masks = []
    for v in s0_leaves:
        if v not in seen_v:
            seen_v.add(v)
            base_vs.append(v)
            base_masks.append(read_bits(40, v))

    idx_leaf = text.index("def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)")
    preamble_after_import = text[text.index("\n") + 1 : idx_leaf + len("def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)")]

    m_last = re.search(r'rw \[show get s(\d+) (\d+) = (\d+) by decide \+kernel\]', text)
    final_mask = int(m_last.group(3))
    assumps = [(lit // 2, bool(lit & 1)) for lit in mask_to_lits(final_mask)]

    sol_idx = text.index("theorem OMA.solution :")
    sol_text = text[sol_idx:]
    m_intro = re.search(r'^  intro (.+)$', sol_text, re.M)
    intro_vars = m_intro.group(1).strip().split()
    j_vars = [x for x in intro_vars if re.match(r'^j\d+$', x)]

    m_setup = re.search(r'(  have incl :.+?have result := Reuse27\.last \(plus l z d\) \(Reuse27\.link hp orient incl fit\))', sol_text, re.S)
    setup_block = m_setup.group(1)

    # Extract each have b<N> block
    have_blocks = {}
    have_pat = re.compile(r'(  have b(\d+) : plus l z d \2 = (?:true|false) := by\n(?:    .+\n)+)')
    for hm in have_pat.finditer(sol_text):
        have_blocks[int(hm.group(2))] = hm.group(1)

    return {
        "sig_params": sig_params,
        "proof_map": proof_map,
        "base_vs": base_vs,
        "base_masks": base_masks,
        "preamble_after_import": preamble_after_import,
        "assumps": assumps,
        "intro_vars": intro_vars,
        "n_j": len(j_vars),
        "setup_block": setup_block,
        "have_blocks": have_blocks,
    }

def run_cdcl_trace(base_masks, assumps):
    max_var = 130
    for m in base_masks:
        if m:
            v = (m.bit_length() - 1) // 2
            if v + 1 > max_var: max_var = v + 1
    lines = [f"{max_var} {len(base_masks)} {len(assumps)}"]
    for v, b in assumps:
        lines.append(f"{v} {1 if b else 0}")
    for m in base_masks:
        lits = mask_to_lits(m)
        lines.append(f"{len(lits)} " + " ".join(map(str, lits)))
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        fname = f.name
    out = subprocess.check_output([CDCL, fname, "--trace"], text=True)
    Path(fname).unlink()
    ol = out.strip().splitlines()
    hdr = ol[0].split()
    assert hdr[0] == "UNSAT", f"Expected UNSAT, got {ol[0]}"
    final_cid = int(hdr[1])
    raw_steps = []
    for line in ol[1:]:
        _, out_c, a, b = line.split()
        raw_steps.append((int(out_c), int(a), int(b)))
    return final_cid, raw_steps

# ---- Build Store tree + helper theorems ----

def build_store_tree(items):
    if len(items) == 1:
        return ('tip', items[0])
    even = items[0::2]
    odd = items[1::2]
    return ('fork', build_store_tree(even), build_store_tree(odd))

def store_to_lean(node):
    if node[0] == 'tip':
        return f"(leaf {node[1]})"
    return f"(.fork {store_to_lean(node[1])} {store_to_lean(node[2])})"

def count_tips(node):
    if node[0] == 'tip': return 1
    return count_tips(node[1]) + count_tips(node[2])

def proof_to_lean(node, proof_map):
    if node[0] == 'tip':
        return proof_map[node[1]]
    return f"⟨{proof_to_lean(node[1], proof_map)},{proof_to_lean(node[2], proof_map)}⟩"

def emit_store_helpers(s0_tree, sig_params, proof_map):
    helpers = []
    def build_link(node, path):
        if count_tips(node) <= 20:
            name = "b" + path
            st_str = store_to_lean(node)
            pr_str = proof_to_lean(node, proof_map)
            helpers.append(
                f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n\n"
                f"theorem {name} {sig_params} : Claims (plus t p d) {st_str} :=\n  {pr_str}"
            )
            return f"{name} h ori sub fit"
        l = build_link(node[1], path + "L")
        r = build_link(node[2], path + "R")
        return f"⟨{l},{r}⟩"
    link_body = build_link(s0_tree, "")
    return helpers, link_body

def make_new_have_block(v_split, layer_bit, is_true, j_name):
    slot = (v_split + 1) if layer_bit == 0 else (65 + v_split)
    cmp_op = "=" if layer_bit == 0 else "≠"
    val_str = "true" if is_true else "false"
    final_line = f"    exact eq.mpr ({j_name}.mpr trivial)" if is_true else f"    exact Bool.eq_false_iff.mpr (fun a => {j_name}.mp (eq.mp a))"
    return (
        f"  have b{slot} : plus l z d {slot} = {val_str} := by\n"
        f"    rw [plus,if_pos (by decide)]\n"
        f"    have eq : total l z d {slot} = true ↔ (∃ i,(z i).2.val={v_split} ∧ (z i).1{cmp_op}(z 0).1) := by\n"
        f"      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]\n"
        f"      change assign z (slot {v_split} {layer_bit}) = true ↔ _\n"
        f"      rw [cell (p:=z) (by decide) (by decide)]\n"
        f"      simp [Seen,col,layer,pack]\n"
        f"{final_line}\n"
    )

def emit_reduction(target, parent_file, split_v, n_j):
    parent_target, hk = target.rsplit(".H", 1)
    parent_mod = "R_" + parent_target.replace(".", "_")
    my_mod = "R_" + target.replace(".", "_") + "_R1"

    p_txt = (REPO / parent_file).read_text()
    m = re.search(rf"def H{hk} : Prop :=(.+?)(?=\ndef H|\ntheorem main)", p_txt, re.S)
    assert m, f"Missing H{hk} in {parent_file}"
    body = m.group(1).strip()
    assert body.endswith("False")
    prefix = body[:-len("False")].rstrip()

    hyps = []
    for idx, (b1, b0) in enumerate([(False, False), (False, True), (True, False), (True, True)], 1):
        s1 = "True" if b1 else "False"
        s0 = "True" if b0 else "False"
        h_body = (
            f"{prefix}\n"
            f"((∃ i,(z i).2.val={split_v} ∧ (z i).1≠(z 0).1) ↔ {s1}) →\n"
            f"((∃ i,(z i).2.val={split_v} ∧ (z i).1=(z 0).1) ↔ {s0}) →\n"
            f"False"
        )
        assert len(h_body) <= 2000, f"Hyp H{idx} too long: {len(h_body)}"
        hyps.append(f"def H{idx} : Prop :=\n{h_body}")

    j_list = " ".join(f"j{i}" for i in range(n_j))
    j_sp = (" " + j_list) if j_list else ""
    main_thm = (
        f"theorem main : H1 → H2 → H3 → H4 → OMA.{parent_mod}.H{hk} := by\n"
        f"  intro A B C D d mem z inj adj ends l holes seen dbl _s _n orient{j_sp}\n"
        f"  by_cases e0 : (∃ i,(z i).2.val={split_v} ∧ (z i).1≠(z 0).1)\n"
        f"  · by_cases e1 : (∃ i,(z i).2.val={split_v} ∧ (z i).1=(z 0).1)\n"
        f"    · exact D d mem z inj adj ends l holes seen dbl orient{j_sp} (by simp [e0]) (by simp [e1])\n"
        f"    · exact C d mem z inj adj ends l holes seen dbl orient{j_sp} (by simp [e0]) (by simp [e1])\n"
        f"  · by_cases e1 : (∃ i,(z i).2.val={split_v} ∧ (z i).1=(z 0).1)\n"
        f"    · exact B d mem z inj adj ends l holes seen dbl orient{j_sp} (by simp [e0]) (by simp [e1])\n"
        f"    · exact A d mem z inj adj ends l holes seen dbl orient{j_sp} (by simp [e0]) (by simp [e1])"
    )
    return (
        f"import OMAReductions.{parent_mod}\n"
        f"import Mathlib\n"
        f"namespace OMA.{my_mod}\n"
        + "\n".join(hyps) + "\n"
        + main_thm + "\n"
        + f"end OMA.{my_mod}\n"
    )

def emit_child_leaf(info, target, child_idx, split_v, b1, b0):
    v0, v1 = split_v + 1, 65 + split_v
    assumps = info["assumps"] + [(v0, b0), (v1, b1)]
    final_cid, raw_steps = run_cdcl_trace(info["base_masks"], assumps)

    used_base_ids = []
    used_base_set = set()
    if not raw_steps:
        used_base_ids.append(final_cid)
        used_base_set.add(final_cid)
    else:
        for out_c, a, b in raw_steps:
            for x in (a, b):
                if x < len(info["base_masks"]) and x not in used_base_set:
                    used_base_set.add(x)
                    used_base_ids.append(x)

    M = len(used_base_ids)
    cid_to_slot = {orig_id: idx for idx, orig_id in enumerate(used_base_ids)}
    slot_mask = {idx: info["base_masks"][orig_id] for idx, orig_id in enumerate(used_base_ids)}

    used_base_vs = [info["base_vs"][orig_id] for orig_id in used_base_ids]
    s0_tree = build_store_tree(used_base_vs)

    def sim_get(node, idx):
        while node[0] == 'fork':
            node = node[2] if (idx & 1) else node[1]
            idx >>= 1
        return read_bits(40, node[1])
    for idx in range(M):
        assert sim_get(s0_tree, idx) == slot_mask[idx]

    mapped_steps = []
    next_slot = M
    for out_c, a, b in raw_steps:
        sa, sb = cid_to_slot[a], cid_to_slot[b]
        ma, mb = slot_mask[sa], slot_mask[sb]
        mc = combine(ma, mb)
        cid_to_slot[out_c] = next_slot
        slot_mask[next_slot] = mc
        mapped_steps.append((next_slot, sa, sb, mc))
        next_slot += 1

    final_slot = cid_to_slot[final_cid]
    final_mask = slot_mask[final_slot]
    assert final_slot < 32768

    allowed = 0
    for v, b in assumps:
        allowed |= 1 << (2 * v + (1 if b else 0))
    assert (final_mask & ~allowed) == 0, "Disallowed literal in final_mask!"
    assert final_mask < (1 << 258), "final_mask >= 2^258!"

    CHUNK = 512
    chunks = [mapped_steps[i:i+CHUNK] for i in range(0, len(mapped_steps), CHUNK)]
    last_use_stage = {}
    for st_idx, ch in enumerate(chunks):
        for (i, sa, sb, _) in ch:
            last_use_stage[sa] = st_idx
            last_use_stage[sb] = st_idx

    sim_s = dict((i, slot_mask[i]) for i in range(M))
    splice_lines = []
    for r, ch in enumerate(chunks):
        idx0 = ch[0][0]
        n = len(ch)
        code = compact_pack([(i, sa, sb) for (i, sa, sb, _) in ch])
        unp = compact_unpack(n, idx0, code)
        assert unp == [(i, sa, sb) for (i, sa, sb, _) in ch]
        run_s = dict(sim_s)
        for (i, sa, sb) in unp:
            run_s[i] = combine(run_s[sa], run_s[sb])
            assert run_s[i] == slot_mask[i]
        carry_slots = []
        for (i, _, _, mc) in ch:
            if (last_use_stage.get(i, -1) > r) or (r == len(chunks) - 1 and i == final_slot):
                carry_slots.append((i, mc))
        a_entries = [i + 32768 * encode_bits(mc) for (i, mc) in carry_slots]
        for ent in a_entries:
            sl = ent % 32768
            vl = read_bits(7128, ent // 32768)
            assert run_s[sl] == vl
        for (i, mc) in carry_slots:
            sim_s[i] = mc
        splice_lines.append(f"def a{r} : List Nat := [{','.join(map(str, a_entries))}]")
        splice_lines.append(f"def s{r+1} := Replay.carry s{r} a{r}")
        splice_lines.append(
            f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
            f"theorem ok{r} : fits (run {n} s{r} {idx0} (Replay.Compact.unpack {n} {idx0} {code})) a{r} = true := by decide +kernel"
        )
        splice_lines.append(
            f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
            f"theorem step{r} {{f : Nat → Bool}} (h : Good f s{r}) : Good f s{r+1} := splice h ok{r}"
        )

    assert sim_s[final_slot] == final_mask

    helpers, link_body = emit_store_helpers(s0_tree, info["sig_params"], info["proof_map"])
    s0_str = store_to_lean(s0_tree)
    K = len(chunks)
    if K == 0:
        last_body = (
            f"  have h := init c {final_slot}\n"
            f"  rw [show get s0 {final_slot} = {final_mask} by decide +kernel] at h\n"
            f"  exact h"
        )
    else:
        chain = "init c"
        for r in range(K):
            chain = f"step{r} ({chain})"
        last_body = (
            f"  have h := {chain} {final_slot}\n"
            f"  rw [show get s{K} {final_slot} = {final_mask} by decide +kernel] at h\n"
            f"  exact h"
        )

    lits = mask_to_lits(final_mask)
    used_vars = sorted(set(l // 2 for l in lits))
    var_val = dict(assumps)
    b_params = "\n".join(f"    (b{v} : f {v} = {'true' if var_val[v] else 'false'})" for v in used_vars)
    disj = " ∨ ".join(f"z.val={l}" for l in lits)
    rfls = "|".join(["rfl"] * len(lits))
    b_names = ",".join(f"b{v}" for v in used_vars)
    b_args = " ".join(f"b{v}" for v in used_vars)

    block27_str = (
        f"open CertV Q7.Orbit001247 Q7.VReach\n"
        f"theorem unit27 {{f : Nat → Bool}} {{x : Nat}} (h : CertV.Valid f (CertV.pos x)) : f x = true := by\n"
        f"  obtain ⟨i,hi,v⟩ := h\n"
        f"  simp [CertV.pos,Nat.testBit_two_pow] at hi\n"
        f"  subst i\n"
        f"  simpa using v\n"
        f"set_option maxHeartbeats 2000000 in\n"
        f"theorem block27 (f : Nat → Bool) (h : Replay.Sat f {final_mask})\n"
        f"{b_params}\n"
        f"    : False := by\n"
        f"  obtain ⟨i,hit,ok⟩ := h\n"
        f"  have lo : i < 258 := by\n"
        f"    by_contra! h\n"
        f"    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show {final_mask} < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit\n"
        f"    contradiction\n"
        f"  have c := (show ∀ z : Fin 258, ({final_mask} : Nat).testBit z.val → {disj} by decide +kernel) ⟨i,lo⟩ hit\n"
        f"  rcases c with {rfls} <;> simp [{b_names}] at ok"
    )

    my_mod = "R_" + target.replace(".", "_") + "_R1"
    j_new1 = f"j{info['n_j']}"
    j_new0 = f"j{info['n_j'] + 1}"
    intro_str = " ".join(info["intro_vars"] + [j_new1, j_new0])
    have_strs = []
    for v in used_vars:
        if v == v0:
            have_strs.append(make_new_have_block(split_v, 0, b0, j_new0))
        elif v == v1:
            have_strs.append(make_new_have_block(split_v, 1, b1, j_new1))
        else:
            assert v in info["have_blocks"], f"Missing have_block for var {v}"
            have_strs.append(info["have_blocks"][v])

    sol_str = (
        f"set_option maxHeartbeats 2000000 in\n"
        f"theorem OMA.solution : OMA.{my_mod}.H{child_idx} := by\n"
        f"  intro {intro_str}\n"
        f"{info['setup_block']}\n"
        + "".join(have_strs)
        + f"  exact block27 (plus l z d) result {b_args}\n"
    )

    full = (
        f"import OMAReductions.{my_mod}\n"
        + info["preamble_after_import"] + "\n"
        + "\n".join(helpers) + "\n"
        + f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n\ndef s0 : Store := {s0_str}\n"
        + f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n\n"
        + f"theorem link {info['sig_params']} : Claims (plus t p d) s0 :=\n  {link_body}\n"
        + ("\n".join(splice_lines) + "\n" if splice_lines else "")
        + f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
        + f"theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f {final_mask} := by\n{last_body}\n"
        + f"end Q7.VReach.Reuse27\n"
        + block27_str + "\n"
        + sol_str
    )
    assert len(full.encode("utf-8")) <= 524288, f"File > 512 KiB: {len(full)}"
    return full, len(mapped_steps), M, K

def main():
    t0 = time.time()
    cases = json.loads((REPO / "cases.json").read_text())
    plan = json.loads(Path("/workspace/snake-in-the-box-q7/c7_delivery_work/oom_splits_plan.json").read_text())

    g18 = list(plan["oom18_51941207498"].keys())
    g19 = list(plan["fail18_51941929418"].keys())
    assert set(g18).isdisjoint(set(g19)), "Overlap between 18 and 18!"

    sv = json.loads(Path("/workspace/snake-in-the-box-q7/c7_run_51941207498/success_verdicts.json").read_text())
    acc80 = set(sv.keys()) if isinstance(sv, dict) else {x.get("job", x.get("group")) for x in sv}
    assert set(g18).isdisjoint(acc80) and set(g19).isdisjoint(acc80), "Overlap with accepted!"

    stats = []
    new_files = []
    for section, d in [("51941207498", plan["oom18_51941207498"]), ("51941929418", plan["fail18_51941929418"])]:
        for g, meta in d.items():
            split_v = meta["v"]
            c = cases[g]
            assert c["subgoals"] == 0, f"{g} already split!"
            target = c["target"]
            old_leaf_path = REPO / c["file"]
            old_text = old_leaf_path.read_text()
            info = extract_leaf_info(old_text)

            red_rel = f"reductions/{target}.R1.lean"
            red_text = emit_reduction(target, c["inputs"][-1], split_v, info["n_j"])
            red_bytes = red_text.encode("utf-8")
            (REPO / red_rel).write_bytes(red_bytes)
            red_sha = hashlib.sha256(red_bytes).hexdigest()
            new_files.append((red_rel, red_sha))

            c["file"] = red_rel
            c["sha256"] = red_sha
            c["subgoals"] = 4

            child_inputs = c["inputs"] + [red_rel]
            child_sizes = []
            child_steps = []
            for idx, (b1, b0) in enumerate([(False, False), (False, True), (True, False), (True, True)], 1):
                cg = f"{g}{idx}"
                assert cg not in cases, f"Child {cg} already in cases.json!"
                ctarget = f"{target}.R1.H{idx}"
                crel = f"proofs/{ctarget}.lean"
                ctext, nst, nbase, nspl = emit_child_leaf(info, target, idx, split_v, b1, b0)
                cbytes = ctext.encode("utf-8")
                (REPO / crel).write_bytes(cbytes)
                csha = hashlib.sha256(cbytes).hexdigest()
                new_files.append((crel, csha))
                cases[cg] = {
                    "target": ctarget,
                    "file": crel,
                    "sha256": csha,
                    "inputs": child_inputs,
                    "subgoals": 0,
                }
                child_sizes.append(len(cbytes))
                child_steps.append(nst)
            stats.append((section, g, split_v, child_sizes, child_steps))

    (REPO / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")

    cand_map = {}
    for line in (REPO / "candidates.sha256").read_text().splitlines():
        if not line.strip(): continue
        h, fn = line.split("  ", 1)
        cand_map[fn] = h
    for rel, sha in new_files:
        cand_map[rel] = sha
    (REPO / "candidates.sha256").write_text("".join(f"{cand_map[fn]}  {fn}\n" for fn in sorted(cand_map)))

    sums_map = {}
    for line in (REPO / "SHA256SUMS").read_text().splitlines():
        if not line.strip(): continue
        h, fn = line.split("  ", 1)
        sums_map[fn] = h
    for rel, sha in new_files:
        sums_map[rel] = sha
    for meta_fn in ["cases.json", "candidates.sha256"]:
        sums_map[meta_fn] = hashlib.sha256((REPO / meta_fn).read_bytes()).hexdigest()
    (REPO / "SHA256SUMS").write_text("".join(f"{sums_map[fn]}  {fn}\n" for fn in sorted(sums_map)))

    max_sz = max(max(x[3]) for x in stats)
    max_st = max(max(x[4]) for x in stats)
    print(f"GENERATED AND BIT-EXACT VERIFIED {len(stats)} splits ({len(stats)} reductions + {4*len(stats)} child leaves = {len(new_files)} new files) in {time.time()-t0:.2f}s!")
    print(f"Max child size: {max_sz} bytes ({max_sz/1024:.1f} KiB) | Max child steps: {max_st}")
    Path("/workspace/snake-in-the-box-q7/c7_delivery_work/generated_splits_summary.json").write_text(json.dumps(stats, indent=2))

if __name__ == "__main__":
    main()
