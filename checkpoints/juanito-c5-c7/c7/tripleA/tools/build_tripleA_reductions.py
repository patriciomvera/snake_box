#!/usr/bin/env python3
"""
Build the complete t356u-legal 2..4-premise reduction tree for TripleA
under v22_R1_H2_R1.H1 from tripleA_tree_plan.json (CAP=65000 compact leaves).
Every reduction contains ONLY H1..Hk + theorem main (no Store4/Prog defs).
"""
import hashlib, json, subprocess, sys
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
OUT_REDS = TA / "reductions"
LINT_PY = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/lean_env/oma_local_26b4f6bc/tools/lint.py")

BASE_PARENT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1"
TRIPLEA_ROOT = BASE_PARENT + ".H1"
CAP = 65000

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
    if not hyps:
        return base + " False"
    extra = " → ".join(hyp_clause(v, b) for v, b in hyps)
    return base + "\n " + extra + " → False"

def annotate(node):
    if node["kind"] == "leaf":
        node["sub_leaves"] = 1
        node["sub_steps"] = node["steps"]
        return node
    annotate(node["left_false"])
    annotate(node["right_true"])
    node["sub_leaves"] = node["left_false"]["sub_leaves"] + node["right_true"]["sub_leaves"]
    node["sub_steps"] = node["left_false"]["sub_steps"] + node["right_true"]["sub_steps"]
    return node

def is_compact_leaf(node) -> bool:
    return node["kind"] == "leaf" or node["sub_steps"] <= CAP

def main():
    plan = json.loads((TA / "tripleA_tree_plan.json").read_text())
    tree = annotate(plan["tree"])
    OUT_REDS.mkdir(parents=True, exist_ok=True)

    reductions = []
    compact_leaves = []

    def emit_node(node, target_h: str, parent_mod: str, parent_field: str, hyps: list[tuple[int, bool]]):
        if is_compact_leaf(node):
            compact_leaves.append({
                "target": target_h,
                "parent_mod": parent_mod,
                "parent_field": parent_field,
                "hyps": hyps,
                "sub_steps": node["sub_steps"],
                "sub_leaves": node["sub_leaves"],
            })
            return

        r_target = target_h + ".R1"
        r_mod = mod_name(r_target)
        v0 = node["var"]
        L = node["left_false"]
        R = node["right_true"]

        # Build 2..4 children by expanding L and/or R if they are non-leaf splits
        children = []
        # Each child: (subnode, extra_hyps_list)
        if not is_compact_leaf(L):
            vL = L["var"]
            children.append((L["left_false"],  [(v0, False), (vL, False)]))
            children.append((L["right_true"],  [(v0, False), (vL, True)]))
            expand_L = True
        else:
            children.append((L, [(v0, False)]))
            expand_L = False

        if not is_compact_leaf(R):
            vR = R["var"]
            children.append((R["left_false"],  [(v0, True), (vR, False)]))
            children.append((R["right_true"],  [(v0, True), (vR, True)]))
            expand_R = True
        else:
            children.append((R, [(v0, True)]))
            expand_R = False

        n_ch = len(children)
        h_defs = []
        for idx, (_, ex) in enumerate(children, 1):
            h_defs.append(f"def H{idx} : Prop :=\n{prop_body(hyps + ex)}")

        j_names = [f"j{i}" for i in range(len(hyps))]
        j_str = (" " + " ".join(j_names)) if j_names else ""
        h_args = " ".join(f"h{i}" for i in range(1, n_ch + 1))
        h_types = " → ".join(f"H{i}" for i in range(1, n_ch + 1))

        # Proof body using by_cases on v0, then optionally vL / vR
        lines = [
            f"import OMAReductions.{parent_mod}",
            "import Mathlib",
            f"namespace OMA.{r_mod}",
            *h_defs,
            f"theorem main : {h_types} → OMA.{parent_mod}.{parent_field} := by",
            f"  intro {h_args} z inj adj ends l holes seen dbl{j_str}",
            f"  by_cases e0 : {pred_str(v0)}",
        ]
        # Note: in Lean 4, by_cases puts positive branch FIRST, negative branch SECOND!
        # Right branch (v0 = True):
        r_idx_start = 3 if expand_L else 2
        if expand_R:
            vR = R["var"]
            lines += [
                f"  · by_cases eR : {pred_str(vR)}",
                f"    · exact h{r_idx_start+1} z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eR, iff_true, iff_false])",
                f"    · exact h{r_idx_start} z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eR, iff_true, iff_false])",
            ]
        else:
            lines += [
                f"  · exact h{r_idx_start} z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false])",
            ]
        # Left branch (v0 = False):
        if expand_L:
            vL = L["var"]
            lines += [
                f"  · by_cases eL : {pred_str(vL)}",
                f"    · exact h2 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eL, iff_true, iff_false])",
                f"    · exact h1 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false]) (by simp only [eL, iff_true, iff_false])",
            ]
        else:
            lines += [
                f"  · exact h1 z inj adj ends l holes seen dbl{j_str} (by simp only [e0, iff_true, iff_false])",
            ]
        lines.append(f"end OMA.{r_mod}")
        text = "\n".join(lines) + "\n"
        out_p = OUT_REDS / f"{r_target}.lean"
        out_p.write_text(text)
        reductions.append({
            "target": r_target,
            "file": str(out_p),
            "bytes": len(text.encode("utf-8")),
            "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
            "premises": n_ch,
            "parent_mod": parent_mod,
            "parent_field": parent_field,
        })

        for idx, (subnode, ex) in enumerate(children, 1):
            emit_node(subnode, f"{r_target}.H{idx}", r_mod, f"H{idx}", hyps + ex)

    emit_node(tree, TRIPLEA_ROOT, mod_name(BASE_PARENT), "H1", [])
    meta = {
        "cap_steps": CAP,
        "reductions_count": len(reductions),
        "compact_leaves_count": len(compact_leaves),
        "max_reduction_bytes": max(r["bytes"] for r in reductions),
        "reductions": reductions,
        "compact_leaves": compact_leaves,
    }
    (TA / "tripleA_compact_manifest.json").write_text(json.dumps(meta, indent=2) + "\n")

    # Lint first 5 reductions with official lint.py
    lint_ok = 0
    for r in reductions[:5]:
        p = subprocess.run([sys.executable, str(LINT_PY), "--code", r["file"]], capture_output=True, text=True)
        if p.returncode == 0:
            lint_ok += 1
        else:
            print("LINT FAIL:", r["target"], p.stdout, p.stderr)
    print(f"Generated {len(reductions)} TripleA reductions (max {meta['max_reduction_bytes']} B) and {len(compact_leaves)} compact leaves. Sample lint: {lint_ok}/5 OK.")

if __name__ == "__main__":
    main()
