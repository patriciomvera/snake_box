#!/usr/bin/env python3
"""
Complete, zero-sorry TripleA collective single-terminal proof emitter for tripa_0245 (leaf[245]).
Sole remaining residual of ALL of H4 (27/28 already accepted).
Reuses the exact ReplayFast + Good4 + outputs_ok + collect (exact List.Mem) architecture
proven & accepted on tripa_0258 (09298726) and tripa_0170 (81b103cf).

Genuine deterministic 4-premise reduction leaf[245].R1 on v84, v122, v29 (ZERO SAT search, same res.txt DAG):
  - H1 (v84=False): SINGLE-TERMINAL COLLECTIVE PROOF combining v60=False and v60=True
    into ONE ReplayFast run (2 exact final masks via outputs_ok + collect, ~17.8k union steps).
  - H2 (v84=True, v122=False, v29=False): single compact leaf (~10,330 steps).
  - H3 (v84=True, v122=False, v29=True):  single compact leaf (~22,400 steps).
  - H4 (v84=True, v122=True):             single compact leaf (~25,142 steps).
"""
import argparse, hashlib, json, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
PREAMBLE_PATH = WORK / "tripleA_preamble.lean"
V1_DIR = Path("/tmp/_pubK/checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_v1")
sys.path.insert(0, str(WORK))
sys.path.insert(0, str(V1_DIR))
import emit_tripleA_leaf as E
import emit_tripleA_collective_v1 as C1


def emit_4way_reduction(target_h: str, parent_mod: str, parent_field: str,
                        base_hyps: list[tuple[int, bool]], v0: int, v1: int, v2: int) -> str:
    """Genuine 4-premise t356u reduction:
      H1: v0=F
      H2: v0=T, v1=F, v2=F
      H3: v0=T, v1=F, v2=T
      H4: v0=T, v1=T
    """
    r_target = target_h + ".R1"
    r_mod = C1.mod_name(r_target)
    h1 = C1.prop_body(base_hyps + [(v0, False)])
    h2 = C1.prop_body(base_hyps + [(v0, True), (v1, False), (v2, False)])
    h3 = C1.prop_body(base_hyps + [(v0, True), (v1, False), (v2, True)])
    h4 = C1.prop_body(base_hyps + [(v0, True), (v1, True)])
    j_names = [f"j{i}" for i in range(len(base_hyps))]
    j_str = (" " + " ".join(j_names)) if j_names else ""
    lines = [
        f"import OMAReductions.{parent_mod}",
        "import Mathlib",
        f"namespace OMA.{r_mod}",
        f"def H1 : Prop :=\n{h1}",
        f"def H2 : Prop :=\n{h2}",
        f"def H3 : Prop :=\n{h3}",
        f"def H4 : Prop :=\n{h4}",
        f"theorem main : H1 → H2 → H3 → H4 → OMA.{parent_mod}.{parent_field} := by",
        f"  intro h1 h2 h3 h4 z inj adj ends l holes seen dbl{j_str}",
        f"  by_cases e0 : {C1.pred_str(v0)}",
        f"  · by_cases e1 : {C1.pred_str(v1)}",
        f"    · exact h4 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true]) (by simp only [e1, iff_true])",
        f"    · by_cases e2 : {C1.pred_str(v2)}",
        f"      · exact h3 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true]) (by simp only [e1, iff_false]) (by simp only [e2, iff_true])",
        f"      · exact h2 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true]) (by simp only [e1, iff_false]) (by simp only [e2, iff_false])",
        f"  · exact h1 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_false])",
        f"end OMA.{r_mod}",
    ]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Emit complete runnable TripleA collective 0245 sources")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()
    (args.out_dir / "reductions").mkdir(parents=True, exist_ok=True)
    (args.out_dir / "proofs").mkdir(parents=True, exist_ok=True)

    t0 = time.time()
    man = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    lm = man["compact_leaves"][245]
    t245 = lm["target"]
    hyps245 = [tuple(x) for x in lm["hyps"]]
    preamble = PREAMBLE_PATH.read_text()
    C = E.load_physical_clauses(TA)
    root_dag = E.load_res_dag(TA / "res.txt")

    # 1. Genuine 4-premise reduction leaf[245].R1 (v0=84, v1=122, v2=29)
    r_target = t245 + ".R1"
    r_mod = C1.mod_name(r_target)
    r_src = emit_4way_reduction(t245, lm["parent_mod"], lm["parent_field"], hyps245, v0=84, v1=122, v2=29)
    (args.out_dir / "reductions" / f"{r_target}.lean").write_text(r_src)

    # 2. H1 (v84=False): COLLECTIVE SINGLE-TERMINAL PROOF combining v60=F and v60=T
    h1_target = r_target + ".H1"
    h1_src, h1_meta = C1.emit_collective_2branch_proof(r_mod, "H1", hyps245 + [(84, False)], 60, root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h1_target}.lean").write_text(h1_src)

    # 3. H2, H3, H4: safe compact single leaves (all <= 25.2k steps)
    h2_target = r_target + ".H2"
    h2_src, h2_meta = C1.emit_single_leaf_safe(r_mod, "H2", hyps245 + [(84, True), (122, False), (29, False)], root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h2_target}.lean").write_text(h2_src)

    h3_target = r_target + ".H3"
    h3_src, h3_meta = C1.emit_single_leaf_safe(r_mod, "H3", hyps245 + [(84, True), (122, False), (29, True)], root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h3_target}.lean").write_text(h3_src)

    h4_target = r_target + ".H4"
    h4_src, h4_meta = C1.emit_single_leaf_safe(r_mod, "H4", hyps245 + [(84, True), (122, True)], root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h4_target}.lean").write_text(h4_src)

    # Accepted TripleA ancestry
    V22_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"
    parts = t245.split(".")
    base_len = len((V22_ROOT + ".H2.R1.H1").split("."))
    ta_anc = []
    for i in range(base_len + 1, len(parts) + 1):
        if parts[i - 1] == "R1":
            a = ".".join(parts[:i])
            p_ta = TA / "reductions" / f"{a}.lean"
            ta_anc.append({
                "target": a,
                "sha256": hashlib.sha256(p_ta.read_bytes()).hexdigest(),
                "bytes": p_ta.stat().st_size,
                "receipt_path": f"checkpoints/juanito-c5-c7/c7/tripleA/accepted_reductions/{a}/verdict.json",
            })

    manifest = {
        "schema": "tripleA_collective_cert_0245_v1",
        "status": "SOURCE_PUBLISHED_READY_FOR_SINGLE_OFFICIAL_CHECK",
        "leaf_id": "tripa_0245",
        "leaf_index": 245,
        "branch": "H4 (sole remaining residual of all 28 H4 leaves)",
        "original_source": {
            "ref": "88c9901f4f13422d8c7757fcabe3c54d4f8aae8e",
            "path": f"checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/leaves/{t245}.lean",
            "sha256": "2cbe2758590831f2c0e0b3d067b227d5d93a1a53e4fcfbae5c2eef9b1ca8e791",
            "archived_steps": 56937,
        },
        "candidate_parent": {"leaf_index": 245, "target": t245, "hyps": lm["hyps"]},
        "accepted_tripleA_ancestry": ta_anc,
        "budget_caps": {"max_bytes": 500000, "max_steps_target": 27000, "max_slot_15bit": 8192},
        "elapsed_emit_sec": round(time.time() - t0, 2),
        "emitted_artifacts": {
            "reduction": {
                "target": r_target,
                "path": f"reductions/{r_target}.lean",
                "bytes": len(r_src.encode("utf-8")),
                "sha256": hashlib.sha256(r_src.encode("utf-8")).hexdigest(),
                "premises": 4,
                "split_vars": [84, 122, 29],
            },
            "proofs": {
                h1_target: {"path": f"proofs/{h1_target}.lean", **h1_meta},
                h2_target: {"path": f"proofs/{h2_target}.lean", **h2_meta},
                h3_target: {"path": f"proofs/{h3_target}.lean", **h3_meta},
                h4_target: {"path": f"proofs/{h4_target}.lean", **h4_meta},
            },
        },
    }
    (args.out_dir / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest["emitted_artifacts"], indent=2))


if __name__ == "__main__":
    main()
