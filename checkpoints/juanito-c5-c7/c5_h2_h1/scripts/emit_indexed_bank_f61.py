#!/usr/bin/env python3
"""
Indexed-Bank-v1 + Store4 (ReplayFast) Emitter for F61 depth-3 frontier nodes
(F61.R1.H{1..4}.R1.H{1..4}.R1), preserving all 5 already-accepted F61 reductions untouched.
ZERO SAT search -- replays archived f61_leaves.bin + F61-checked physical.py verbatim.
"""
import argparse, json, os, struct, sys, time
from pathlib import Path

COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
sys.path.insert(0, str(COL / "scripts"))
from emit_indexed_bank_c5 import (
    R1_ROOT, build_standalone_replay_fast, build_bank_fn_expr, build_bank_theorem,
    idx4_expr_str, encode_store4_prog, compile_single_leaf_store4,
    clause_to_bits, phys_prefix, bool_hyp,
)
from emit_f61_collective import build_header_and_proofs, SNODE_FMT, SNODE_SZ, EVEN5462, EVEN_MASK_N


def emit_f61_indexed_bank(out_dir: Path, wanted_d3: list[str], max_leaves_per_sub: int):
    t0 = time.time()
    # Load F61 C & PROOFS & physical header (strip ReplayFast from physical header for H1!)
    full_hdr, PROOFS = build_header_and_proofs()
    # Remove ReplayFast from H1 physical header to keep H1 compact
    hl = full_hdr.splitlines()
    i0 = next(i for i, l in enumerate(hl) if l.strip() == "namespace ReplayFast")
    i1 = next(i for i in range(i0 + 1, len(hl)) if hl[i].strip() == "end ReplayFast")
    f61_phys_header = "\n".join(hl[:i0] + hl[i1 + 1:])
    if "namespace Q7.FiveReach.Reuse27" in f61_phys_header and "end Q7.FiveReach.Reuse27" not in f61_phys_header:
        f61_phys_header = f61_phys_header.replace("\nset_option maxRecDepth 65536 in\n\nnamespace Q7.FiveReach\n", "\nend Q7.FiveReach.Reuse27\n\nnamespace Q7.FiveReach\n", 1)
    rf_header = build_standalone_replay_fast()

    sys.path.insert(0, str(WORK / "unpacked/F61-checked"))
    old_cwd = os.getcwd()
    os.chdir(WORK / "unpacked/F61-checked")
    if "physical" in sys.modules:
        del sys.modules["physical"]
    import physical as phys_f61
    os.chdir(old_cwd)
    C_f61 = phys_f61.C

    fm = json.loads((COL / "f61/f61_4way_map.json").read_text())
    splits = {}
    plan_leaves = {}
    for l in (WORK / "f61_plan.txt").read_text().splitlines():
        toks = l.split()
        if toks[0] == "SPLIT":
            splits[toks[1]] = int(toks[2])
        elif toks[0] == "LEAF":
            plan_leaves[toks[1]] = (int(toks[2]), int(toks[3]), toks[4:])

    f61_prefix = f"{R1_ROOT}.H2.R1."
    old_to_d3 = {}
    d3_meta = {}
    for lf in fm["leaves"]:
        d3 = ".".join(lf["new_target"][len(f61_prefix):].split(".")[:3])
        old_to_d3[lf["old_id"]] = d3
        if d3 not in d3_meta:
            # Recover old_sub_root (depth 4 binary old_id)
            old_parts = lf["old_id"].split(".")
            # old_root is "H1", depth 4 = 4 splits = 4 * 2 tokens after H1 => 9 tokens
            d3_meta[d3] = (".".join(old_parts[:9]), [tuple(x) for x in lf["path"][:4]])

    if not wanted_d3:
        wanted_d3 = sorted(d3_meta.keys())

    sub_roots = {k: set() for k in wanted_d3}
    sub_blobs = {k: [] for k in wanted_d3}
    with open(WORK / "f61_leaves.bin", "rb") as fp:
        while True:
            hdr = fp.read(4)
            if not hdr:
                break
            id_len = struct.unpack("<I", hdr)[0]
            nid = fp.read(id_len).decode()
            dp = struct.unpack("<I", fp.read(4))[0]
            path = [struct.unpack("<ii", fp.read(8)) for _ in range(dp)]
            n_nodes, sink, lit_len = struct.unpack("<III", fp.read(12))
            d3 = old_to_d3[nid]
            if d3 not in sub_roots:
                fp.seek(n_nodes * SNODE_SZ + lit_len * 2, 1)
                continue
            raw_nodes = fp.read(n_nodes * SNODE_SZ)
            raw_lits = fp.read(lit_len * 2)
            r_cnt = 0
            for idx in range(n_nodes):
                is_r, oid = struct.unpack_from("<II", raw_nodes, idx * SNODE_SZ)
                if is_r:
                    sub_roots[d3].add(oid)
                    r_cnt += 1
            sub_blobs[d3].append((nid, path, n_nodes, sink, n_nodes - r_cnt, raw_nodes, raw_lits))

    red_dir = out_dir / "reductions"
    prf_dir = out_dir / "proofs"
    red_dir.mkdir(parents=True, exist_ok=True)
    prf_dir.mkdir(parents=True, exist_ok=True)
    summary = {"donor": "f61", "subtrees": {}}

    for d3 in wanted_d3:
        old_sub_root, root_path = d3_meta[d3]
        oids = sorted(sub_roots[d3])
        oid_to_bidx = {oid: i for i, oid in enumerate(oids)}
        n_bank = len(oids)
        clause_bits = [clause_to_bits(C_f61[oid - 1]) for oid in oids]
        max_lits = max(len(bs) for bs in clause_bits)

        # d3 is e.g. "H1.R1.H2"; parent reduction is {R1_ROOT}.H2.R1.H1.R1, field is H2
        d3_parts = d3.split(".")
        parent_stem = f"{R1_ROOT}.H2.R1.{d3_parts[0]}.R1"
        parent_ns = parent_stem.replace(".", "_")
        h_field = d3_parts[2]
        rb_target = f"{parent_stem}.{h_field}.R1"
        rb_ns = rb_target.replace(".", "_")
        tag_short = f"{d3_parts[0]}{h_field}"
        bank_name = f"f61Bank{tag_short}"
        bank_ref = f"OMA.R_{rb_ns}.{bank_name}"

        bank_fn_expr = build_bank_fn_expr(clause_bits, bits_per_lit=13, max_lits=max_lits, page_size=16)
        bank_thm = build_bank_theorem(bank_name, bank_fn_expr)

        f_conj = " ∧ ".join(f"f {var} = {'true' if val == 1 else 'false'}" for var, val in root_path)
        h1_prop = (
            phys_prefix("[0, 12, 48, 61]", root_path)
            + "∃ f : Nat → Bool,\n"
            + f"    (∀ i < {n_bank}, ∃ k, ((Classical.choose {bank_ref}) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) ∧ {f_conj}"
        )
        h2_prop = bool_hyp(bank_ref, n_bank, root_path)
        assert len(h1_prop) <= 2000, f"F61 {d3} H1 too long: {len(h1_prop)}"
        assert len(h2_prop) <= 2000, f"F61 {d3} H2 too long: {len(h2_prop)}"

        rb_src = (
            f"import OMAReductions.R_{parent_ns}\nimport Mathlib\n"
            f"namespace OMA.R_{rb_ns}\n{bank_thm}"
            f"def H1 : Prop :=\n{h1_prop}\ndef H2 : Prop :=\n{h2_prop}\n"
            f"theorem main : H1 → H2 → OMA.R_{parent_ns}.{h_field} := by\n"
            "  intro h1 h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1 j2 j3\n"
            "  obtain ⟨fn, hf, hb0, hb1, hb2, hb3⟩ := h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3\n"
            "  exact h2 fn hf hb0 hb1 hb2 hb3\n"
            f"end OMA.R_{rb_ns}\n"
        )
        rb_bytes = rb_src.encode()
        assert len(rb_bytes) <= 500000, f"F61 RootBank too big: {len(rb_bytes)}"
        (red_dir / f"{rb_target}.lean").write_bytes(rb_bytes)
        page_size = 64
        n_pages = (n_bank + page_size - 1) // page_size
        page_lemmas = []
        for pg_i in range(n_pages):
            lo = pg_i * page_size
            hi = min(n_bank, lo + page_size)
            cnt = hi - lo
            arms = [f"  | {k} => exact {PROOFS[oids[lo + k] - 1]}" for k in range(cnt)]
            page_lemmas.append(
                f"set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in\ntheorem pg{pg_i} {{p : Wedge.Path}} {{d t}} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : {lo} ≤ i) (hhi : i < {hi}) :\n"
                "    CertFive.Valid (total t p d) (B i) := by\n"
                "  have h_eq : i = " + f"{lo}" + " + (i - " + f"{lo}" + ") := by omega\n"
                f"  dsimp only [B]\n  rw [h_eq, Classical.choose_spec {bank_ref}]\n"
                "  let hv1 := total t\n"
                "  let hv2 : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → hv1 p d x = Q7.FiveReach.assign p x := fun b => beforeF (p:=p) (t:=t) b\n"
                "  let ct0 := counters (t:=t) (p:=p) (d:=d)\n"
                "  let l3 := (labels (p:=p) (t:=t) (d:=d)).1\n"
                "  let l5 := (labels (p:=p) (t:=t) (d:=d)).2\n"
                f"  match h_k : i - {lo} with\n"
                + "\n".join(arms)
                + f"\n  | _ + {cnt} => omega"
            )
        def disp_f61(lo_p: int, hi_p: int, ind: str = "  ") -> str:
            if lo_p + 1 == hi_p:
                return f"{ind}exact pg{lo_p} h sub i (by omega) (by omega)"
            mid_p = (lo_p + hi_p) // 2
            mid_i = mid_p * page_size
            return f"{ind}by_cases hm{mid_p} : i < {mid_i}\n{ind}·\n{disp_f61(lo_p, mid_p, ind + '  ')}\n{ind}·\n{disp_f61(mid_p, hi_p, ind + '  ')}"
        bp_lines = []
        for idx_p, (var, val) in enumerate(root_path):
            col = (var - 1) % 64; lay = (var - 1) // 64
            if val == 1:
                bp_lines.append(
                    f"  have hb{idx_p} : total t p u {var} = true := by\n"
                    "    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]\n"
                    f"    change assign p (slot {col} {lay}) = true\n"
                    "    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]\n"
                    f"    obtain ⟨i, hq, hs⟩ := j{idx_p}\n"
                    f"    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩"
                )
            else:
                bp_lines.append(
                    f"  have hb{idx_p} : total t p u {var} = false := by\n"
                    "    rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]\n"
                    f"    change ¬(assign p (slot {col} {lay}) = true)\n"
                    "    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]\n"
                    "    rintro ⟨i, hq, hl⟩\n"
                    f"    apply j{idx_p}\n"
                    f"    exact ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩"
                )
        h1_target = f"{rb_target}.H1"
        h1_src = (
            f"import OMAReductions.R_{rb_ns}\nimport Mathlib\n\n{f61_phys_header}\n\n"
            f"namespace F61Bank{tag_short}Proof\nopen Wedge Wedge.Glued CertFive Q7.FiveReach\n"
            ""
            f"noncomputable abbrev B : Nat → Nat := Classical.choose {bank_ref}\n"
            ""
            "theorem coord (q : Word 6) (x : Nat) (b : x < 64) :\n"
            "    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by\n"
            "  constructor\n  · intro e; funext i; rw [← e, pack_bit]\n"
            "  intro e; obtain ⟨v, h⟩ := recover x b; rw [← h] at e ⊢; simp only [pack_bit] at e; rw [e]\n\n"
            + "\n\n".join(page_lemmas)
            + "\n\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n"
            + f"theorem allBank {{p : Wedge.Path}} {{d t}} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hi : i < {n_bank}) :\n"
            + "    CertFive.Valid (total t p d) (B i) := by\n"
            + disp_f61(0, n_pages)
            + f"\n\nend F61Bank{tag_short}Proof\n\nopen Wedge Q7.FiveReach CertFive F61Bank{tag_short}Proof\n\n"
            + "set_option maxHeartbeats 20000000 in\n"
            + f"theorem OMA.solution : OMA.R_{rb_ns}.H1 := by\n"
            + "  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1 j2 j3\n"
            + "  let p : Wedge.Path := fun i => (s i, q i)\n"
            + "  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩\n"
            + "  obtain ⟨t, u, h⟩ := projection p g\n"
            + "  have cnt : jumps (List.ofFn s) = 5 := by\n    rw [sh]; simp only [List.append_assoc, jumpsRun, stepRun, lastRun]; decide\n"
            + "  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by\n"
            + "    rw [List.ofFn_succ, jumps]; apply congrArg (changes (s 0)); unfold tailSides; apply congrArg List.ofFn; funext i; apply congrArg s; exact Fin.ext (by simp)\n"
            + "  rw [← eq, cnt] at h\n"
            + "  have ne : s 0 ≠ s 51 := by\n    have i := congrArg List.head? sh; have j := congrArg List.getLast? sh\n"
            + "    rw [List.ofFn_succ] at i; rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j\n"
            + "    simp [List.replicate_succ] at i; simp [List.getLast?_append] at j; simp [i, j]\n"
            + "  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by\n    intro x hx\n    have lt : x < 64 := by simp at hx; omega\n    exact Carries.port (has x hx) lt h\n"
            + "  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩\n"
            + "\n".join(bp_lines)
            + "\n  refine ⟨total t p u, ?_, hb0, hb1, hb2, hb3⟩\n  intro i hi\n  exact allBank hp incl i hi\n"
        )
        h1_bytes = h1_src.encode()
        if len(h1_bytes) <= 500000:
            (prf_dir / f"{h1_target}.lean").write_bytes(h1_bytes)
            print(f"  [F61 {d3} H1] {len(h1_bytes)}B")
        else:
            print(f"  [F61 {d3} H1] {len(h1_bytes)}B (>500KB)")

        # Pure-Boolean 4-way reductions under H2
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
                children = [(1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]), (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]), (3, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]), (4, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)])]
                body = [f"  intro h1 h2 h3 h4 f hf{j_str}", f"  cases bv0 : f {v0}", f"  · cases bv2 : f {v2}", f"    · exact h4 f hf{j_str} bv0 bv2", f"    · exact h3 f hf{j_str} bv0 bv2", f"  · cases bv1 : f {v1}", f"    · exact h2 f hf{j_str} bv0 bv1", f"    · exact h1 f hf{j_str} bv0 bv1"]
            elif c1_split:
                v1 = splits[c1]
                children = [(1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]), (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]), (3, c2, path + [(v0, 0)])]
                body = [f"  intro h1 h2 h3 f hf{j_str}", f"  cases bv0 : f {v0}", f"  · exact h3 f hf{j_str} bv0", f"  · cases bv1 : f {v1}", f"    · exact h2 f hf{j_str} bv0 bv1", f"    · exact h1 f hf{j_str} bv0 bv1"]
            elif c2_split:
                v2 = splits[c2]
                children = [(1, c1, path + [(v0, 1)]), (2, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]), (3, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)])]
                body = [f"  intro h1 h2 h3 f hf{j_str}", f"  cases bv0 : f {v0}", f"  · cases bv2 : f {v2}", f"    · exact h3 f hf{j_str} bv0 bv2", f"    · exact h2 f hf{j_str} bv0 bv2", f"  · exact h1 f hf{j_str} bv0"]
            else:
                children = [(1, c1, path + [(v0, 1)]), (2, c2, path + [(v0, 0)])]
                body = [f"  intro h1 h2 f hf{j_str}", f"  cases bv0 : f {v0}", f"  · exact h2 f hf{j_str} bv0", f"  · exact h1 f hf{j_str} bv0"]
            rlines = [f"import OMAReductions.{p_mod}", "import Mathlib", f"namespace OMA.{r_mod}"]
            for idx_c, _, cpath in children:
                hp = bool_hyp(bank_ref, n_bank, cpath)
                assert len(hp) <= 2000
                rlines.append(f"def H{idx_c} : Prop :=")
                rlines.append(hp)
            rlines.append(f"theorem main : " + " → ".join(f"H{idx_c}" for idx_c, _, _ in children) + f" → OMA.{p_mod}.{p_field} := by")
            rlines.extend(body)
            rlines.append(f"end OMA.{r_mod}")
            b = ("\n".join(rlines) + "\n").encode()
            (red_dir / f"{r_target}.lean").write_bytes(b)
            bool_reds.append({"target": r_target, "arity": len(children), "bytes": len(b)})
            for idx_c, oc, cpath in children:
                emit_bool_node(oc, f"{r_target}.H{idx_c}", r_mod, f"H{idx_c}", cpath)

        emit_bool_node(old_sub_root, f"{rb_target}.H2", f"R_{rb_ns}", "H2", root_path)

        # Emit pure-Boolean Store4 leaves
        blobs = sorted(sub_blobs[d3], key=lambda x: x[4])
        if max_leaves_per_sub > 0 and len(blobs) > max_leaves_per_sub:
            idxs = sorted(set([0, len(blobs)//2, len(blobs)-1]))
            blobs = [blobs[i] for i in idxs[:max_leaves_per_sub]]

        emitted_leaves = []
        for nid, path, n_nodes, sink, n_steps, raw_nodes, raw_lits in blobs:
            new_target, p_mod, p_field, bpath = bool_leaf_map[nid]
            all_lits = struct.unpack(f"<{len(raw_lits)//2}H", raw_lits) if raw_lits else ()
            roots = []
            steps = []
            for idx in range(n_nodes):
                is_r, oid, a, b, k, off, ln, _ = struct.unpack_from(SNODE_FMT, raw_nodes, idx * SNODE_SZ)
                m = 0
                for bt in all_lits[off : off + ln]:
                    m |= (1 << bt)
                if is_r:
                    roots.append((idx, oid_to_bidx[oid], m))
                else:
                    steps.append((idx, a, b, k, m))
            idx4_tree, tokens, depth, final_mask, max_slot = compile_single_leaf_store4(roots, steps, EVEN5462)
            prog_expr, n_words = encode_store4_prog(tokens)
            path_map = {var: (val, ip) for ip, (var, val) in enumerate(bpath)}
            final_bits = []
            tmp_m = final_mask
            bit = 0
            while tmp_m:
                if tmp_m & 1:
                    var = bit // 2; pol = bit % 2; val, ip = path_map[var]
                    assert (pol == 0 and val == 0) or (pol == 1 and val == 1)
                    final_bits.append((bit, var, val, ip))
                tmp_m >>= 1; bit += 1
            j_intro = " " + " ".join(f"j{i}" for i in range(len(bpath)))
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
                    f"  have hlo : k < {top_bit} := by\n    by_contra! hge\n"
                    f"    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show {final_mask} < 2^{top_bit} by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk\n"
                    "    contradiction\n"
                    f"  have hc := (show ∀ z : Fin {top_bit}, ({final_mask} : Nat).testBit z.val = true → {disj} by decide +kernel) ⟨k, hlo⟩ hk\n  dsimp only at hc\n"
                    f"{close_tac}"
                )
            leaf_src = (
                f"import OMAReductions.{p_mod}\nimport Mathlib\n\n{rf_header}\n\n"
                "namespace F61BoolLeaf\nopen ReplayFast\n\n"
                "def pg := ReplayFast.packedGroup\ndef q := ReplayFast.Prog.seq\n\n"
                f"def bankFn : Nat → Nat :=\n  {bank_fn_expr}\n\n"
                f"set_option maxRecDepth 1000000 in\ndef idxTree : Idx4 := {idx4_expr_str(idx4_tree)}\n\n"
                "def s0 : Store4 := build4 bankFn idxTree\n\n"
                "set_option maxRecDepth 1000000 in\n" + f"def prog : Prog := {prog_expr}\n\n"
                "set_option maxRecDepth 1000000 in\n" + f"theorem idx_ok : allLt {n_bank} idxTree = true := rfl\n\n"
                "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 2000000000 in\n"
                f"theorem bank_eval_ok : (runProg {depth} (evenMask {EVEN_MASK_N}) (s0, get4 s0 0) prog).2 = {final_mask} := rfl\n\n"
                "end F61BoolLeaf\n\nopen ReplayFast F61BoolLeaf\n\n"
                "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n"
                f"theorem OMA.solution : OMA.{p_mod}.{p_field} := by\n"
                f"  intro f hf{j_intro}\n"
                f"  have hb : Classical.choose {bank_ref} = bankFn := Classical.choose_spec {bank_ref}\n"
                "  have hs0 : Good4 f s0 := by\n    unfold s0\n    rw [← hb]\n    exact good4_build4 hf idxTree idx_ok\n"
                f"  have res : Sat f {final_mask} := finish_target {depth} {EVEN_MASK_N} hs0 prog bank_eval_ok\n"
                f"{finish_body}\n"
            )
            lb = leaf_src.encode()
            assert len(lb) <= 500000, f"F61 bool leaf too big: {new_target} = {len(lb)}"
            (prf_dir / f"{new_target}.lean").write_bytes(lb)
            emitted_leaves.append({"target": new_target, "old_id": nid, "bytes": len(lb), "roots": len(roots), "steps": len(steps), "depth": depth, "max_slot": max_slot})

        summary["subtrees"][d3] = {
            "rootbank_target": rb_target, "rootbank_bytes": len(rb_bytes),
            "n_bank": n_bank, "bool_reductions_emitted": len(bool_reds),
            "bool_leaves_emitted": len(emitted_leaves), "sample_leaves": emitted_leaves,
        }
        print(f"[F61 {d3}] RootBank={len(rb_bytes)}B, n_bank={n_bank}, bool_reds={len(bool_reds)}, bool_leaves={len(emitted_leaves)}")

    (out_dir / "F61_INDEXED_BANK_SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Done F61 in {time.time() - t0:.2f}s -> {out_dir}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d3", default="H1.R1.H2,H1.R1.H1,H4.R1.H2")
    ap.add_argument("--max-leaves", type=int, default=5)
    ap.add_argument("--out-dir", type=Path, default=COL / "indexed_bank" / "f61")
    args = ap.parse_args()
    wanted = [x.strip() for x in args.d3.split(",") if x.strip()]
    emit_f61_indexed_bank(args.out_dir, wanted, args.max_leaves)
