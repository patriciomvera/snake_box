#!/usr/bin/env python3
"""
PROPOSED — NOT RUN — NOT ACCEPTED (source generation only; no checker execution).
Complete, zero-sorry TripleA collective single-terminal proof emitter (v1).

Architecture:
  Reuses the exact ReplayFast + Good4 + outputs_ok + collect (exact List.Mem)
  architecture proven on C5 (9adaa95b / ea04d5a5) and Prototype B (bfee823e),
  adapted to TripleA's physical signature:
    - evenMask 13 (832 vars), Replay.readBits 16 (11-bit literal digits)
    - 15-bit tokens (slot cap 8192), 60-bit words (4 tokens/word)
    - Safe s=1 layer peel proof (fixing the 5-leaf layer tactic failure)

Candidate block:
  leaf[258] (53,110 steps, OOM'd locally at 15 GiB, unaccepted in shard_15,
  not in oom-static, sibling 257 & cousins 256/259 accepted).
  Split deterministically from archived res.txt (ZERO SAT search) via a genuine
  new 3-premise t356u reduction on physical variables v29 and v78:
    - H1 (v29=False): SINGLE-TERMINAL COLLECTIVE PROOF combining 2 exact branches
      (v91=False: 7,215 steps; v91=True: 21,624 steps) into ONE ReplayFast run
      (~24.6k unique union steps, 2 exact final masks via outputs_ok + collect).
    - H2 (v29=True, v78=False): single compact leaf (26,847 steps).
    - H3 (v29=True, v78=True):  single compact leaf (23,425 steps).
"""
import argparse, hashlib, json, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
PREAMBLE_PATH = WORK / "tripleA_preamble.lean"
sys.path.insert(0, str(WORK))
import emit_tripleA_leaf as E


def mod_name(target: str) -> str:
    return "R_" + target.replace(".", "_")


def pred_str(var: int) -> str:
    x = (var - 1) % 64
    s = (var - 1) // 64
    op = "=" if s == 0 else "≠"
    return f"(∃ i : Fin 52, (z i).2.val = {x} ∧ (z i).1 {op} (z 0).1)"


def hyp_clause(var: int, val: bool) -> str:
    return f"({pred_str(var)} ↔ {'True' if val else 'False'})"


def prop_body(hyps: list[tuple[int, bool]]) -> str:
    base = (
        "∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →\n"
        " (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\n"
        " ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →\n"
        " (z 0).1 ≠ (z 51).1 →\n"
        " ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →\n"
        " (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →\n"
        " (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →"
    )
    extra = " → ".join(hyp_clause(v, b) for v, b in hyps)
    return base + "\n " + extra + " → False"


def emit_3way_reduction(target_h: str, parent_mod: str, parent_field: str,
                        base_hyps: list[tuple[int, bool]], v0: int, vR: int) -> str:
    """Emit genuine t356u 3-premise reduction: H1 (v0=F), H2 (v0=T, vR=F), H3 (v0=T, vR=T)."""
    r_target = target_h + ".R1"
    r_mod = mod_name(r_target)
    h1 = prop_body(base_hyps + [(v0, False)])
    h2 = prop_body(base_hyps + [(v0, True), (vR, False)])
    h3 = prop_body(base_hyps + [(v0, True), (vR, True)])
    j_names = [f"j{i}" for i in range(len(base_hyps))]
    j_str = (" " + " ".join(j_names)) if j_names else ""
    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        f"namespace OMA.{r_mod}",
        f"def H1 : Prop :=\n{h1}",
        f"def H2 : Prop :=\n{h2}",
        f"def H3 : Prop :=\n{h3}",
        f"theorem main : H1 → H2 → H3 → OMA.{parent_mod}.{parent_field} := by",
        f"  intro h1 h2 h3 z inj adj ends l holes seen dbl{j_str}",
        f"  by_cases e0 : {pred_str(v0)}",
        f"  · by_cases eR : {pred_str(vR)}",
        f"    · exact h3 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eR, iff_true, iff_false])",
        f"    · exact h2 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eR, iff_true, iff_false])",
        f"  · exact h1 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false])",
        f"end OMA.{r_mod}",
    ]
    return "\n".join(lines) + "\n"


def build_peel_block(hyps: list[tuple[int, bool]], target_val: int) -> list[str]:
    """Safe peel_all block using Prototype B's exact s=1 layer fix (no split/simp_all failure)."""
    hyp_by_bit = {}
    for idx_h, (v, val) in enumerate(hyps):
        bit = (2 * v + 1) if val else (2 * v)
        hyp_by_bit[bit] = (idx_h, v, val)
    set_bits = [b for b in range(target_val.bit_length()) if (target_val >> b) & 1]
    for b in set_bits:
        assert b in hyp_by_bit, f"bit {b} not covered by hyps"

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
            if s == 0:
                side_proof = (
                    "by\n"
                    "        have heq : (p i).1 = (p 0).1 := by\n"
                    "          by_contra hne\n"
                    "          simp [Q7.OrbitH7.layer, hne] at hs\n"
                    "        simpa only [p, Wedge.restore27] using heq"
                )
            else:
                side_proof = (
                    "by\n"
                    "        have hne : (p i).1 ≠ (p 0).1 := by\n"
                    "          intro he\n"
                    "          simp [Q7.OrbitH7.layer, he] at hs\n"
                    "        simpa only [p, Wedge.restore27] using hne"
                )
            op = "=" if s == 0 else "≠"
            peel_cases.append(
                f"  · change Q7.OrbitH7.ext p d {v} ≠ true\n"
                f"    intro hv\n"
                f"    rw [Q7.OrbitH7.before (by decide)] at hv\n"
                f"    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := {x}) (s := {s}) (by decide) (by decide)).mp hv\n"
                f"    have hpred : (∃ i : Fin 52, (z i).2.val = {x} ∧ (z i).1 {op} (z 0).1) :=\n"
                f"      ⟨i, (hcol i).symm.trans hi, {side_proof}⟩\n"
                f"    exact (j{idx_h}.mp hpred)"
            )

    if set_bits:
        bits_list = "[" + ", ".join(str(b) for b in set_bits) + "]"
        rcases_pat = " | ".join(["rfl"] * len(set_bits))
        return [
            f"  refine peel_all {bits_list} 0x{target_val:x} hsat ?_ (by rfl)",
            "  intro k hk",
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk",
            f"  rcases hk with {rcases_pat}" if len(set_bits) > 1 else "  subst hk",
            *peel_cases,
        ]
    return ["  exact peel_all [] 0x0 hsat (by intro k hk; cases hk) rfl"]


def physical_bridge_lines() -> list[str]:
    return [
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
    ]


def compile_union_multi_output(root_dag, branch_hyps_list):
    """Exact union DAG compiler with O(1) flat canonical keys + 15-bit packing guard."""
    is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid = root_dag

    union_bases_set = set()
    canon_to_id = {}
    node_map = {}
    topo_keys = []
    branches = []

    for hyps in branch_hyps_list:
        ub, ls, root_i, tval = E.restrict_dag_hyps(root_dag, hyps)
        union_bases_set.update(ub)
        local_key = {bi: ("B", bi) for bi in ub}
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
        branches.append({
            "hyps": hyps,
            "individual_bases": len(ub),
            "individual_steps": len(ls),
            "root_key": local_key[root_i],
            "target_val": tval,
        })

    union_bases = sorted(union_bases_set)
    U = len(union_bases)
    base_to_slot = {("B", bi): sl for sl, bi in enumerate(union_bases)}
    items = [(idx_to_cid[bi], base_mask[bi]) for bi in union_bases]
    target_root_keys = {b["root_key"] for b in branches}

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
        assert sim_acc == vc, f"rf_res mismatch at union step {step_i}"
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
    assert max_sl <= 8192, f"max_sl={max_sl} > 8192"
    expr, nw = E.encode_packed_prog(toks, max_depth=6)
    return {
        "items": items,
        "union_bases": U,
        "union_steps": len(topo_keys),
        "max_slot": max_sl,
        "depth": depth,
        "packed_words": nw,
        "token_count": len(toks),
        "prog_expr": expr,
        "branches": branches,
    }


def emit_collective_2branch_proof(parent_mod: str, parent_field: str,
                                  parent_hyps: list[tuple[int, bool]], split_var: int,
                                  root_dag, C, preamble: str) -> tuple[str, dict]:
    """Emit ONE complete, zero-sorry single-terminal collective proof closing parent_field
    by combining its 2 exact sub-branches (split_var=False, split_var=True) via
    ReplayFast.runProg -> Good4 -> outputs_ok -> collect (exact List.Mem)."""
    b0_hyps = parent_hyps + [(split_var, False)]
    b1_hyps = parent_hyps + [(split_var, True)]
    comp = compile_union_multi_output(root_dag, [b0_hyps, b1_hyps])

    s0_tree = E.build_balanced_store(comp["items"])
    b_theorems = []
    def emit_link_node(node, tag, d):
        if d == 0 or node[0] != "fork":
            s_name = f"st{tag}"
            th_name = f"b{tag}"
            b_theorems.append(f"private def {s_name} : Replay.Store := {E.store_expr_str(node)}")
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\n"
                f"set_option maxHeartbeats 90000000 in\n"
                f"private theorem {th_name} {{p : Wedge.Path}} {{d t}} (h : Q7.OrbitH7.Physical d t p) : "
                f"Replay.Claims (Q7.OrbitH7.ext p d) {s_name} :=\n  {E.proof_tree_str(node, C)}"
            )
            return s_name, f"({th_name} h)"
        sl, pl = emit_link_node(node[1], tag + "L", d - 1)
        sr, pr = emit_link_node(node[2], tag + "R", d - 1)
        return f"(.fork {sl} {sr})", f"⟨{pl},{pr}⟩"

    U = comp["union_bases"]
    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    s0_str, link_body = emit_link_node(s0_tree, "", chunk_depth)

    b0, b1 = comp["branches"]
    sl0, tv0 = b0["out_slot"], b0["target_val"]
    sl1, tv1 = b1["out_slot"], b1["target_val"]
    depth = comp["depth"]

    j_parent = " ".join(f"j{i}" for i in range(len(parent_hyps)))
    j_child = " ".join(f"j{i}" for i in range(len(parent_hyps) + 1))

    # Build the 2 local branch theorems (each projects its exact clause from collect via by decide)
    branch_blocks = []
    for binfo, bname in [(b0, "collectiveBranch1"), (b1, "collectiveBranch2")]:
        tv = binfo["target_val"]
        peel = build_peel_block(binfo["hyps"], tv)
        branch_blocks += [
            "set_option maxHeartbeats 4000000 in",
            "open Wedge CertH7 Q7.OrbitH7 in",
            f"private theorem {bname} :",
            prop_body(binfo["hyps"]) + " := by",
            f"  intro z inj adj ends l holes seen dbl {j_child}",
            *physical_bridge_lines(),
            "  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys",
            f"  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x{tv:x} := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x{tv:x} (by decide)",
            *peel,
            "",
        ]

    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        preamble,
        "namespace TripleACollective",
        "open Wedge CertH7 Q7.OrbitH7 Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)",
        *b_theorems,
        f"def s0 : Store := {s0_str}",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        "theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=",
        f"  {link_body}",
        "private abbrev q := ReplayFast.Prog.seq",
        "set_option maxRecDepth 65536 in",
        "private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0",
        "set_option maxRecDepth 65536 in",
        f"private def pr : ReplayFast.Prog := {comp['prog_expr']}",
        "set_option maxRecDepth 65536 in",
        f"private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg {depth} (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr",
        "set_option maxRecDepth 524288 in",
        "set_option maxHeartbeats 2000000000 in",
        f"private theorem outputs_ok : [ReplayFast.get4 done.1 {sl0}, ReplayFast.get4 done.1 {sl1}] = [0x{tv0:x}, 0x{tv1:x}] := by rfl",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        f"theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ ([0x{tv0:x}, 0x{tv1:x}] : List Nat), Replay.Sat f m := by",
        "  have hs := ReplayFast.good4_fromStore2 (Replay.init c)",
        f"  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) {depth} 13 hs (hs 0) pr).1",
        "  intro m hm",
        "  rw [← outputs_ok] at hm",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm",
        "  rcases hm with rfl | rfl",
        f"  · exact hg {sl0}",
        f"  · exact hg {sl1}",
        "end TripleACollective",
        "",
        *branch_blocks,
        f"theorem OMA.solution : OMA.{parent_mod}.{parent_field} := by",
        f"  intro z inj adj ends l holes seen dbl {j_parent}",
        f"  by_cases e0 : {pred_str(split_var)}",
        f"  · exact collectiveBranch2 z inj adj ends l holes seen dbl {j_parent} (by simp only [e0, iff_true, iff_false])",
        f"  · exact collectiveBranch1 z inj adj ends l holes seen dbl {j_parent} (by simp only [e0, iff_true, iff_false])",
    ]
    src = "\n".join(lines) + "\n"
    meta = {
        "kind": "collective_single_terminal",
        "split_var": split_var,
        "union_bases": comp["union_bases"],
        "sum_individual_bases": b0["individual_bases"] + b1["individual_bases"],
        "union_live_steps": comp["union_steps"],
        "sum_individual_steps": b0["individual_steps"] + b1["individual_steps"],
        "max_slot": comp["max_slot"],
        "depth": depth,
        "packed_words": comp["packed_words"],
        "token_count": comp["token_count"],
        "outputs": [
            {"branch": "F", "slot": sl0, "mask": f"0x{tv0:x}", "bits": tv0.bit_count(), "individual_steps": b0["individual_steps"], "individual_bases": b0["individual_bases"]},
            {"branch": "T", "slot": sl1, "mask": f"0x{tv1:x}", "bits": tv1.bit_count(), "individual_steps": b1["individual_steps"], "individual_bases": b1["individual_bases"]},
        ],
        "bytes": len(src.encode("utf-8")),
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }
    return src, meta


def emit_single_leaf_safe(parent_mod: str, parent_field: str,
                          hyps: list[tuple[int, bool]], root_dag, C, preamble: str) -> tuple[str, dict]:
    """Emit a single compact leaf using safe Prototype B layer peel proof."""
    is_base, base_mask, a_idx, b_idx, pivots, idx_to_cid = root_dag
    used_bases, live_steps, root_idx, target_val = E.restrict_dag_hyps(root_dag, hyps)
    items, max_sl, depth, expr, nw = E.compile_leaf_prog(
        used_bases, live_steps, root_idx, target_val, base_mask, idx_to_cid
    )
    s0_tree = E.build_balanced_store(items)
    b_theorems = []
    def emit_link_node(node, tag, d):
        if d == 0 or node[0] != "fork":
            s_name = f"st{tag}"
            th_name = f"b{tag}"
            b_theorems.append(f"private def {s_name} : Replay.Store := {E.store_expr_str(node)}")
            b_theorems.append(
                f"set_option maxRecDepth 65536 in\n"
                f"set_option maxHeartbeats 90000000 in\n"
                f"private theorem {th_name} {{p : Wedge.Path}} {{d t}} (h : Q7.OrbitH7.Physical d t p) : "
                f"Replay.Claims (Q7.OrbitH7.ext p d) {s_name} :=\n  {E.proof_tree_str(node, C)}"
            )
            return s_name, f"({th_name} h)"
        sl, pl = emit_link_node(node[1], tag + "L", d - 1)
        sr, pr = emit_link_node(node[2], tag + "R", d - 1)
        return f"(.fork {sl} {sr})", f"⟨{pl},{pr}⟩"

    U = len(used_bases)
    chunk_depth = 5 if U > 64 else (3 if U > 16 else 0)
    s0_str, link_body = emit_link_node(s0_tree, "", chunk_depth)
    j_str = " ".join(f"j{i}" for i in range(len(hyps)))
    peel = build_peel_block(hyps, target_val)

    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        preamble,
        "namespace TripleALeaf",
        "open Wedge CertH7 Q7.OrbitH7 Replay",
        "def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)",
        *b_theorems,
        f"def s0 : Store := {s0_str}",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 90000000 in",
        "theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=",
        f"  {link_body}",
        "private abbrev q := ReplayFast.Prog.seq",
        "set_option maxRecDepth 65536 in",
        "private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0",
        "set_option maxRecDepth 65536 in",
        f"private def pr : ReplayFast.Prog := {expr}",
        "set_option maxRecDepth 524288 in",
        "set_option maxHeartbeats 2000000000 in",
        f"private theorem ok : (ReplayFast.runProg {depth} (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x{target_val:x} := by rfl",
        f"theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x{target_val:x} :=",
        f"  ReplayFast.finish_target {depth} 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok",
        "end TripleALeaf",
        "",
        "open Wedge CertH7 Q7.OrbitH7 in",
        f"theorem OMA.solution : OMA.{parent_mod}.{parent_field} := by",
        f"  intro z inj adj ends l holes seen dbl {j_str}",
        *physical_bridge_lines(),
        "  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys",
        f"  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x{target_val:x} := TripleALeaf.last (Q7.OrbitH7.ext p d) hc",
        *peel,
    ]
    src = "\n".join(lines) + "\n"
    meta = {
        "kind": "compact_single_leaf",
        "union_bases": U,
        "union_live_steps": len(live_steps),
        "max_slot": max_sl,
        "depth": depth,
        "packed_words": nw,
        "outputs": [{"slot": "acc", "mask": f"0x{target_val:x}", "bits": target_val.bit_count()}],
        "bytes": len(src.encode("utf-8")),
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }
    return src, meta


def main():
    ap = argparse.ArgumentParser(description="Emit complete runnable TripleA collective v1 sources (NO checker execution)")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()
    (args.out_dir / "reductions").mkdir(parents=True, exist_ok=True)
    (args.out_dir / "proofs").mkdir(parents=True, exist_ok=True)

    t0 = time.time()
    man = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    lm258 = man["compact_leaves"][258]
    t258 = lm258["target"]
    hyps258 = [tuple(x) for x in lm258["hyps"]]
    preamble = PREAMBLE_PATH.read_text()
    C = E.load_physical_clauses(TA)
    root_dag = E.load_res_dag(TA / "res.txt")

    # 1. Genuine new 3-premise reduction leaf[258].R1 (v0=29, vR=78)
    r_target = t258 + ".R1"
    r_mod = mod_name(r_target)
    r_src = emit_3way_reduction(t258, lm258["parent_mod"], lm258["parent_field"], hyps258, v0=29, vR=78)
    r_path = args.out_dir / "reductions" / f"{r_target}.lean"
    r_path.write_text(r_src)

    # 2. H1 (v29=False): COMPLETE COLLECTIVE SINGLE-TERMINAL PROOF combining v91=F and v91=T!
    h1_target = r_target + ".H1"
    h1_src, h1_meta = emit_collective_2branch_proof(r_mod, "H1", hyps258 + [(29, False)], 91, root_dag, C, preamble)
    h1_path = args.out_dir / "proofs" / f"{h1_target}.lean"
    h1_path.write_text(h1_src)

    # 3. H2 (v29=True, v78=False) & H3 (v29=True, v78=True): complete safe compact leaves (<= 27k steps)
    h2_target = r_target + ".H2"
    h2_src, h2_meta = emit_single_leaf_safe(r_mod, "H2", hyps258 + [(29, True), (78, False)], root_dag, C, preamble)
    h2_path = args.out_dir / "proofs" / f"{h2_target}.lean"
    h2_path.write_text(h2_src)

    h3_target = r_target + ".H3"
    h3_src, h3_meta = emit_single_leaf_safe(r_mod, "H3", hyps258 + [(29, True), (78, True)], root_dag, C, preamble)
    h3_path = args.out_dir / "proofs" / f"{h3_target}.lean"
    h3_path.write_text(h3_src)

    out_summary = {
        "status": "PROPOSED_NOT_RUN_CANDIDATE_PENDING_ID_COORDINATION",
        "elapsed_s": round(time.time() - t0, 2),
        "reduction": {
            "target": r_target,
            "path": f"reductions/{r_target}.lean",
            "bytes": len(r_src.encode("utf-8")),
            "sha256": hashlib.sha256(r_src.encode("utf-8")).hexdigest(),
            "premises": 3,
            "split_vars": [29, 78],
        },
        "proofs": {
            h1_target: {"path": f"proofs/{h1_target}.lean", **h1_meta},
            h2_target: {"path": f"proofs/{h2_target}.lean", **h2_meta},
            h3_target: {"path": f"proofs/{h3_target}.lean", **h3_meta},
        },
    }
    (args.out_dir / "emission_summary.json").write_text(json.dumps(out_summary, indent=2) + "\n")
    print(json.dumps(out_summary, indent=2))


if __name__ == "__main__":
    main()
