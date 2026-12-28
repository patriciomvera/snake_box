#!/usr/bin/env python3
"""
Complete, zero-sorry TripleA collective single-terminal proof emitter for tripa_0170 (leaf[170]).
Reuses the exact ReplayFast + Good4 + outputs_ok + collect (exact List.Mem) architecture
proven & accepted on tripa_0258 (commit 09298726a5ea973271874512b5f796c0a48211b8).

Target:
  tripa_0170 (leaf[170], shard_01, 51,305 archived steps, original ref 88c9901f,
  SHA-256 52dcd2452956722ba72c71ad740ec81a174f6e6431b895060311dc58f6877aac, 455,413 B).
  Sole residual leaf of its 9-leaf parent subtree (leaves 166..174).

Genuine deterministic 3-premise reduction leaf[170].R1 on v32 and v88 (ZERO SAT search, same res.txt DAG):
  - H1 (v32=True): SINGLE-TERMINAL COLLECTIVE PROOF combining v96=False and v96=True
    into ONE ReplayFast run (2 exact final masks via outputs_ok + collect).
  - H2 (v32=False, v88=False): single compact leaf (~25,015 steps).
  - H3 (v32=False, v88=True):  single compact leaf (~24,685 steps).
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


def emit_3way_reduction_true_first(target_h: str, parent_mod: str, parent_field: str,
                                   base_hyps: list[tuple[int, bool]], v0: int, vR: int) -> str:
    """Genuine 3-premise reduction: H1 (v0=T), H2 (v0=F, vR=F), H3 (v0=F, vR=T)."""
    r_target = target_h + ".R1"
    r_mod = C1.mod_name(r_target)
    h1 = C1.prop_body(base_hyps + [(v0, True)])
    h2 = C1.prop_body(base_hyps + [(v0, False), (vR, False)])
    h3 = C1.prop_body(base_hyps + [(v0, False), (vR, True)])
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
        f"  by_cases e0 : {C1.pred_str(v0)}",
        f"  · exact h1 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true])",
        f"  · by_cases eR : {C1.pred_str(vR)}",
        f"    · exact h3 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_false]) (by simp only [eR, iff_true])",
        f"    · exact h2 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_false]) (by simp only [eR, iff_false])",
        f"end OMA.{r_mod}",
    ]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Emit complete runnable TripleA collective 0170 sources")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()
    (args.out_dir / "reductions").mkdir(parents=True, exist_ok=True)
    (args.out_dir / "proofs").mkdir(parents=True, exist_ok=True)

    t0 = time.time()
    man = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    lm = man["compact_leaves"][170]
    t170 = lm["target"]
    hyps170 = [tuple(x) for x in lm["hyps"]]
    preamble = PREAMBLE_PATH.read_text()
    C = E.load_physical_clauses(TA)
    root_dag = E.load_res_dag(TA / "res.txt")

    # 1. Genuine 3-premise reduction leaf[170].R1 (v0=32, vR=88)
    r_target = t170 + ".R1"
    r_mod = C1.mod_name(r_target)
    r_src = emit_3way_reduction_true_first(t170, lm["parent_mod"], lm["parent_field"], hyps170, v0=32, vR=88)
    (args.out_dir / "reductions" / f"{r_target}.lean").write_text(r_src)

    # 2. H1 (v32=True): COLLECTIVE SINGLE-TERMINAL PROOF combining v96=F and v96=T!
    h1_target = r_target + ".H1"
    h1_src, h1_meta = C1.emit_collective_2branch_proof(r_mod, "H1", hyps170 + [(32, True)], 96, root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h1_target}.lean").write_text(h1_src)

    # 3. H2 (v32=False, v88=False) & H3 (v32=False, v88=True): safe compact leaves (<= 25.1k steps)
    h2_target = r_target + ".H2"
    h2_src, h2_meta = C1.emit_single_leaf_safe(r_mod, "H2", hyps170 + [(32, False), (88, False)], root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h2_target}.lean").write_text(h2_src)

    h3_target = r_target + ".H3"
    h3_src, h3_meta = C1.emit_single_leaf_safe(r_mod, "H3", hyps170 + [(32, False), (88, True)], root_dag, C, preamble)
    (args.out_dir / "proofs" / f"{h3_target}.lean").write_text(h3_src)

    # Collect accepted TripleA ancestry (6 reductions)
    V22_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"
    parts = t170.split(".")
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
        "schema": "tripleA_collective_cert_0170_v1",
        "status": "SOURCE_PUBLISHED_READY_FOR_SINGLE_OFFICIAL_CHECK",
        "leaf_id": "tripa_0170",
        "leaf_index": 170,
        "shard": "shard_01",
        "original_source": {
            "ref": "88c9901f4f13422d8c7757fcabe3c54d4f8aae8e",
            "path": f"checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/leaves/{t170}.lean",
            "bytes": 455413,
            "sha256": "52dcd2452956722ba72c71ad740ec81a174f6e6431b895060311dc58f6877aac",
            "archived_steps": 51305,
        },
        "parent_9leaf_subtree": "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1",
        "candidate_parent": {
            "leaf_index": 170,
            "target": t170,
            "hyps": lm["hyps"],
        },
        "accepted_tripleA_ancestry": ta_anc,
        "budget_caps": {"max_bytes": 500000, "max_steps_target": 27000, "max_slot_15bit": 8192},
        "elapsed_emit_sec": round(time.time() - t0, 2),
        "emitted_artifacts": {
            "reduction": {
                "target": r_target,
                "path": f"reductions/{r_target}.lean",
                "bytes": len(r_src.encode("utf-8")),
                "sha256": hashlib.sha256(r_src.encode("utf-8")).hexdigest(),
                "premises": 3,
                "split_vars": [32, 88],
            },
            "proofs": {
                h1_target: {"path": f"proofs/{h1_target}.lean", **h1_meta},
                h2_target: {"path": f"proofs/{h2_target}.lean", **h2_meta},
                h3_target: {"path": f"proofs/{h3_target}.lean", **h3_meta},
            },
        },
    }
    (args.out_dir / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest["emitted_artifacts"], indent=2))


if __name__ == "__main__":
    main()
