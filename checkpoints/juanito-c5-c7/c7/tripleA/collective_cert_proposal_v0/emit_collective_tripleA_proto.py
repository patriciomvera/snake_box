#!/usr/bin/env python3
"""
PROPOSED — NOT ACCEPTED — PROTOTYPE GENERATOR ONLY.
Deterministic collective-certificate prototype emitter for FUTURE TripleA blocks.

Reads archived tripleA_work/res.txt, tripleA_compact_manifest.json, and physical.py
(ZERO SAT search, ZERO checker execution) and emits:
  1. One proposed ancestor collective-certificate source containing a theorem-only
     collection `coll_entails_valid` over a packed `List Nat` of derived clauses,
     compiled from the union resolution DAG with fail-closed 15-bit token packing guard.
  2. One tiny per-target projection source per leaf in the block, obtaining its exact
     clause via kernel `List.Mem` (`by decide`) and peeling its local hypotheses.

Every emitted file is explicitly marked "PROPOSED — NOT ACCEPTED".
Do NOT run the official checker on real targets without Kai's ID coordination.
"""
import argparse, hashlib, json, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
sys.path.insert(0, str(WORK))
import emit_tripleA_leaf as E


def compile_union_multi_target_prog(root_dag, leaf_metas):
    """Compile the union of restricted DAGs for a block of leaves into ONE multi-output
    packed program (15-bit tokens, fail-closed roundtrip guard)."""
    is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid = root_dag

    per_leaf = []
    union_bases_set = set()
    # Map (nid -> (a, b, rmask)) for union of live steps; note that under different
    # leaf restrictions the same res.txt node id can carry a different restricted mask,
    # so we key live steps by (nid, rmask) to preserve 100% exact soundness!
    # Base nodes are invariant (unrestricted physical clauses).
    canon_to_id = {}  # (rm, a_id, b_id) -> int step id
    node_map = {}     # ("S", sid) -> (a_key, b_key, rmask)
    topo_keys = []

    for lm in leaf_metas:
        ub, ls, root_i, tval = E.restrict_dag_hyps(root_dag, lm["hyps"])
        union_bases_set.update(ub)

        # Build local key mapping for this leaf (flat O(1)-hashable keys!)
        local_key = {}
        for bi in ub:
            local_key[bi] = ("B", bi)
        for nid, na, nb, rm in ls:
            ka = local_key[na]
            kb = local_key[nb]
            sig = (rm, ka, kb)
            sid = canon_to_id.get(sig)
            if sid is None:
                sid = len(topo_keys)
                canon_to_id[sig] = sid
                k = ("S", sid)
                node_map[k] = (ka, kb, rm)
                topo_keys.append(k)
            else:
                k = ("S", sid)
            local_key[nid] = k

        per_leaf.append({
            "meta": lm,
            "used_bases_count": len(ub),
            "live_steps_count": len(ls),
            "root_key": local_key[root_i],
            "target_val": tval,
        })

    union_bases = sorted(union_bases_set)
    U = len(union_bases)
    base_to_slot = {("B", bi): sl for sl, bi in enumerate(union_bases)}
    items = [(idx_to_cid[bi], base_mask[bi]) for bi in union_bases]

    target_root_keys = {p["root_key"] for p in per_leaf}

    # Count uses and last use over topo_keys
    use_cnt = {}
    last_use = {}
    for step_i, k in enumerate(topo_keys):
        ka, kb, _ = node_map[k]
        use_cnt[ka] = use_cnt.get(ka, 0) + 1
        use_cnt[kb] = use_cnt.get(kb, 0) + 1
        last_use[ka] = step_i
        last_use[kb] = step_i

    id_to_slot = dict(base_to_slot)
    sim_store = {sl: items[sl][1] for sl in range(U)}
    nxt = U
    free_s = []
    max_sl = U
    cur_acc_key = ("B", union_bases[0])
    sim_acc = sim_store[0]
    toks = []

    for step_i, k in enumerate(topo_keys):
        ka, kb, vc = node_map[k]
        if ka == cur_acc_key and kb in id_to_slot:
            sb = id_to_slot[kb]
            toks.append((sb << 2) | 2)
            sim_acc = E.rf_res(sim_acc, sim_store[sb])
        elif kb == cur_acc_key and ka in id_to_slot:
            sa = id_to_slot[ka]
            toks.append((sa << 2) | 2)
            sim_acc = E.rf_res(sim_acc, sim_store[sa])
        else:
            sa, sb = id_to_slot[ka], id_to_slot[kb]
            toks.append((sa << 2) | 1)
            toks.append((sb << 2) | 2)
            sim_acc = E.rf_res(sim_store[sa], sim_store[sb])
        assert sim_acc == vc, f"union rf_res mismatch at step {step_i}"
        cur_acc_key = k

        # Free dead non-base, non-target-root slots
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

    # Verify every target root sits in its pinned output slot with exact target_val
    out_slots = []
    for p in per_leaf:
        rk = p["root_key"]
        sl = id_to_slot[rk]
        assert sim_store[sl] == p["target_val"], f"output slot mismatch for {p['meta']['target']}"
        p["out_slot"] = sl
        out_slots.append(sl)

    depth = 6 if max_sl <= 4096 else 7
    assert max_sl <= 8192, f"max_sl={max_sl} exceeds 15-bit slot cap 8192"
    expr, nw = E.encode_packed_prog(toks, max_depth=6)

    return {
        "items": items,
        "union_bases_count": U,
        "union_steps_count": len(topo_keys),
        "max_slot": max_sl,
        "depth": depth,
        "packed_words": nw,
        "token_count": len(toks),
        "prog_expr": expr,
        "per_leaf": per_leaf,
    }


def emit_proposed_collection_source(ancestor_id: str, parent_mod: str, compiled: dict, C) -> str:
    """Emit the PROPOSED ancestor collective-certificate Lean source (format blueprint)."""
    per_leaf = compiled["per_leaf"]
    # Deduplicated ordered list of derived target clauses
    seen_tv = set()
    ent_list = []
    for p in per_leaf:
        tv = p["target_val"]
        if tv not in seen_tv:
            seen_tv.add(tv)
            ent_list.append(tv)

    ent_list_str = "[" + ", ".join(f"0x{tv:x}" for tv in ent_list) + "]"
    slot_checks = ", ".join(f"0x{p['target_val']:x}" for p in per_leaf)
    slot_gets = ", ".join(f"get4 stFinal {p['out_slot']}" for p in per_leaf)

    # Build packed base-clause list (40-bit readBits16 codes, exact mirror of emit_tripleA_leaf)
    base_codes = [f"0x{E.pack_mask_bits(mask):x}" for (_, mask) in compiled["items"]]
    base_chunks = []
    for i in range(0, len(base_codes), 16):
        base_chunks.append("  --    " + ", ".join(base_codes[i:i+16]))
    base_list_comment = ",\n".join(base_chunks[:4]) + (
        f",\n  --    ... ({len(base_codes)} distinct base clauses total, omitted in blueprint summary)"
        if len(base_codes) > 64 else ""
    )

    lines = [
        "/-",
        "  PROPOSED — NOT ACCEPTED — DO NOT SUBMIT WITHOUT KAI COORDINATION",
        f"  Collective certificate prototype for block rooted at: {ancestor_id}",
        f"  Targets covered ({len(per_leaf)}): " + ", ".join(p["meta"]["target"].removeprefix(ancestor_id + ".") for p in per_leaf),
        f"  Union base clauses: {compiled['union_bases_count']} (from {sum(p['used_bases_count'] for p in per_leaf)} leaf instances)",
        f"  Union live steps:   {compiled['union_steps_count']} (from {sum(p['live_steps_count'] for p in per_leaf)} leaf steps)",
        f"  Packing guard:      max_slot={compiled['max_slot']} <= 8192, depth={compiled['depth']}, words={compiled['packed_words']}, tokens={compiled['token_count']} (15-bit roundtrip verified)",
        "  t356u note:         Theorem-only signature (ZERO top-level defs/structures/inductives beyond H1..Hk).",
        "                      Proof body uses let-local verifier over pure Core/Mathlib types (see COLLECTIVE_CERT_FORMAT.md).",
        "-/",
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        "",
        f"namespace OMA.R_PROPOSED_{ancestor_id.replace('.', '_')}",
        "",
        "-- [Genuine H1..Hk Prop definitions for the future block reduction go here, unchanged from t356u.]",
        "",
        "/-- PROPOSED — NOT ACCEPTED.",
        "    Theorem-only collective entailment certificate for the block.",
        "    Every clause c in L_ent is unconditionally entailed by the Q7 physical path hypotheses on z.",
        "    Each descendant leaf obtains its exact clause via kernel-checked `List.Mem` (`by decide`). -/",
        "theorem coll_entails_valid",
        "    (z : Fin 52 → Bool × Fin 64)",
        "    (inj : Function.Injective z)",
        "    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨",
        "      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val)",
        "    (ends : (z 0).1 ≠ (z 51).1)",
        "    (l : List Nat)",
        "    (holes : ((List.range 64).filter fun x => !l.contains x).length = 19)",
        "    (seen : ∀ x, x ∈ l ↔ ∃ i, (z i).2.val = x)",
        "    (dbl : ∀ x ∈ [6, 40, 48], ∃ i j : Fin 52, i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) :",
        f"    ∀ c ∈ ({ent_list_str} : List Nat),",
        "      ∃ b < 258, c.testBit b = true ∧",
        "        (if b % 2 = 0 then",
        "          (∃ i : Fin 52, (z i).2.val = ((b / 2) - 1) % 64 ∧ ((z i).1 == (z 0).1) = (((b / 2) - 1) / 64 == 0))",
        "        else",
        "          ¬ (∃ i : Fin 52, (z i).2.val = ((b / 2) - 1) % 64 ∧ ((z i).1 == (z 0).1) = (((b / 2) - 1) / 64 == 0))) := by",
        "  -- PROPOSED BLUEPRINT BODY (not executed on checker 26b4f6bc):",
        "  -- 1. Build let-local balanced 4-ary base store s0_4 over nested Prod (no top-level inductive Store4)",
        f"  --    from the {compiled['union_bases_count']} deduplicated physical clauses:",
        "  --    base_codes = [",
        base_list_comment,
        "  --    ]",
        "  -- 2. Prove let-local link : Claims (ext p d) s0_4 once for the union of base clauses.",
        f"  -- 3. Execute single multi-output let-local packed replay ({compiled['union_steps_count']} steps,",
        f"  --    {compiled['packed_words']} x 60-bit words, depth={compiled['depth']}, max_slot={compiled['max_slot']}):",
        f"  --    check: ({slot_gets}) = ({slot_checks}) by rfl",
        "  -- 4. Dispatch c ∈ L_ent by rcases on the finite list and translate Replay.Sat to direct z-occupancy.",
        "  sorry -- PROPOSED BLUEPRINT ONLY (NOT ACCEPTED, NOT SUBMITTED)",
        "",
        f"end OMA.R_PROPOSED_{ancestor_id.replace('.', '_')}",
    ]
    return "\n".join(lines) + "\n"


def emit_proposed_target_projection(ancestor_id: str, p: dict) -> str:
    """Emit a tiny PROPOSED per-target projection Lean source (zero preamble, zero Store4/Prog)."""
    lm = p["meta"]
    target = lm["target"]
    parent_mod = lm["parent_mod"]
    parent_field = lm["parent_field"]
    hyps = lm["hyps"]
    tval = p["target_val"]

    hyp_by_bit = {}
    for idx_h, (v, val) in enumerate(hyps):
        bit = (2 * v + 1) if val else (2 * v)
        hyp_by_bit[bit] = (idx_h, v, val)
    set_bits = [b for b in range(tval.bit_length()) if (tval >> b) & 1]
    for b in set_bits:
        assert b in hyp_by_bit, f"bit {b} not covered by hyps in {target}"

    j_names = [f"j{i}" for i in range(len(hyps))]
    j_str = (" " + " ".join(j_names)) if j_names else ""
    disj = " ∨ ".join(f"k = {b}" for b in set_bits)
    rcases_pat = " | ".join(["rfl"] * len(set_bits))

    peel_cases = []
    for b in set_bits:
        idx_h, v, val = hyp_by_bit[b]
        x = (v - 1) % 64
        s = (v - 1) // 64
        cmp_op = "=" if s == 0 else "≠"
        if val:
            # b = 2*v+1 (odd -> negated occupancy in coll_entails_valid), contradicted by j{idx_h} (True)
            peel_cases.append(
                f"  · -- bit {b}: neg var {v} (col {x}, side {s}), falsified by j{idx_h}\n"
                f"    obtain ⟨i, hi, hs⟩ := j{idx_h}.mpr trivial\n"
                f"    exact hsat ⟨i, hi, by simp [hs]⟩"
            )
        else:
            # b = 2*v (even -> positive occupancy in coll_entails_valid), contradicted by j{idx_h} (False)
            peel_cases.append(
                f"  · -- bit {b}: pos var {v} (col {x}, side {s}), falsified by j{idx_h}\n"
                f"    obtain ⟨i, hi, hs⟩ := hsat\n"
                f"    exact j{idx_h}.mp ⟨i, hi, by simpa using hs⟩"
            )

    lines = [
        "/-",
        "  PROPOSED — NOT ACCEPTED — DO NOT SUBMIT WITHOUT KAI COORDINATION",
        f"  Per-target projection proof for: {target}",
        f"  Projects exact clause 0x{tval:x} ({len(set_bits)} literals) from ancestor coll_entails_valid via kernel `List.Mem` (`by decide`).",
        "  Zero repeated preamble, zero base-clause link proofs, zero ReplayFast program.",
        "-/",
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        "",
        f"theorem OMA.solution : OMA.{parent_mod}.{parent_field} := by",
        f"  intro z inj adj ends l holes seen dbl{j_str}",
        f"  obtain ⟨b, hb, htb, hsat⟩ :=",
        f"    OMA.R_PROPOSED_{ancestor_id.replace('.', '_')}.coll_entails_valid",
        f"      z inj adj ends l holes seen dbl 0x{tval:x} (by decide)",
        f"  have hbits : ∀ k < 258, Nat.testBit 0x{tval:x} k = true → {disj} := by decide",
        (f"  rcases hbits b hb htb with {rcases_pat}" if len(set_bits) > 1
         else "  have hb_eq := hbits b hb htb\n  subst hb_eq"),
        *peel_cases,
    ]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Prototype collective-certificate emitter (PROPOSED — NOT ACCEPTED)")
    ap.add_argument("--indices", type=int, nargs="+", default=[247, 248, 249],
                    help="Manifest leaf indices forming a non-overlapping demonstration block")
    ap.add_argument("--ancestor-id", type=str,
                    default="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    man = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    leaves = man["compact_leaves"]
    chosen = [leaves[i] for i in args.indices]

    t0 = time.time()
    root_dag = E.load_res_dag(TA / "res.txt")
    C = E.load_physical_clauses(TA)
    compiled = compile_union_multi_target_prog(root_dag, chosen)

    # Ancestor parent_mod from reductions list
    red_by_t = {r["target"]: r for r in man["reductions"]}
    anc_parent_mod = red_by_t[args.ancestor_id]["parent_mod"]

    coll_src = emit_proposed_collection_source(args.ancestor_id, anc_parent_mod, compiled, C)
    coll_path = args.out_dir / "proposed_collection_R1_H4_R1_H2.lean"
    coll_path.write_text(coll_src)

    # Also write the packed union program hex payload metrics (exact size estimate for full proof body)
    prog_bytes_est = len(compiled["prog_expr"].encode("utf-8"))
    # Estimate full link bytes from distinct union base clauses (~69 B/clause measured on TripleA)
    link_bytes_est = compiled["union_bases_count"] * 69
    preamble_bytes = (WORK / "tripleA_preamble.lean").stat().st_size

    proj_metrics = []
    for idx, p in zip(args.indices, compiled["per_leaf"]):
        psrc = emit_proposed_target_projection(args.ancestor_id, p)
        ppath = args.out_dir / f"proposed_target_{idx}.lean"
        ppath.write_text(psrc)
        proj_metrics.append({
            "leaf_idx": idx,
            "target": p["meta"]["target"],
            "file": ppath.name,
            "proposed_projection_bytes": len(psrc.encode("utf-8")),
            "sha256": hashlib.sha256(psrc.encode("utf-8")).hexdigest(),
            "target_val_hex": f"0x{p['target_val']:x}",
            "target_val_bits": p["target_val"].bit_count(),
            "out_slot": p["out_slot"],
            "standalone_bases": p["used_bases_count"],
            "standalone_steps": p["live_steps_count"],
        })

    metrics = {
        "status": "PROPOSED_NOT_ACCEPTED",
        "ancestor_id": args.ancestor_id,
        "leaf_indices": args.indices,
        "union_bases": compiled["union_bases_count"],
        "sum_standalone_bases": sum(p["used_bases_count"] for p in compiled["per_leaf"]),
        "union_live_steps": compiled["union_steps_count"],
        "sum_standalone_steps": sum(p["live_steps_count"] for p in compiled["per_leaf"]),
        "max_slot": compiled["max_slot"],
        "depth": compiled["depth"],
        "packed_words": compiled["packed_words"],
        "token_count": compiled["token_count"],
        "packing_guard_ok": True,
        "blueprint_collection_bytes": len(coll_src.encode("utf-8")),
        "blueprint_collection_sha256": hashlib.sha256(coll_src.encode("utf-8")).hexdigest(),
        "estimated_full_collection_bytes": preamble_bytes + link_bytes_est + prog_bytes_est,
        "estimated_full_collection_breakdown": {
            "preamble_bytes": preamble_bytes,
            "estimated_union_link_bytes": link_bytes_est,
            "exact_union_prog_bytes": prog_bytes_est,
        },
        "projections": proj_metrics,
        "elapsed_s": round(time.time() - t0, 2),
    }
    (args.out_dir / "block_metrics.json").write_text(json.dumps(metrics, indent=2) + "\n")
    print(json.dumps(metrics, indent=2))


if __name__ == "__main__":
    main()
