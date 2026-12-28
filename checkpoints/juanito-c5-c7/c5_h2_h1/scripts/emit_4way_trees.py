#!/usr/bin/env python3
"""Collapse verified binary F61 and ZH5 plans into 26b4f6bc-compliant 4-way reduction trees (ZERO SAT)."""
import hashlib, json
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
R1_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1"

def hyp_prop(ports_str: str, path: list[tuple[int, int]]) -> str:
    base = f"""  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ({ports_str} : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →"""
    if not path:
        return base + " False"
    lits = []
    for var, val in path:
        col = (var - 1) % 64
        lay = (var - 1) // 64
        bstr = "true" if lay == 0 else "false"
        lits.append(f"seen {col} {bstr}" if val == 1 else f"¬seen {col} {bstr}")
    return base + "\n  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b\n  " + " → ".join(lits) + " → False"

def pred_expr(var: int) -> str:
    col = (var - 1) % 64
    lay = (var - 1) // 64
    bstr = "true" if lay == 0 else "false"
    return f"∃ i, q i = (fun h : Fin 6 => ({col} : Nat).testBit h.val) ∧ (s i == s 0) = {bstr}"

def build_tree(name: str, plan_path: Path, old_root: str, new_root_target: str, ports_str: str, out_dir: Path):
    lines = plan_path.read_text().splitlines()
    splits = {}
    leaves = {}
    for l in lines:
        toks = l.split()
        if toks[0] == "SPLIT":
            splits[toks[1]] = int(toks[2])
        elif toks[0] == "LEAF":
            leaves[toks[1]] = (int(toks[2]), int(toks[3]), toks[4:])

    red_dir = out_dir / "reductions"
    red_dir.mkdir(parents=True, exist_ok=True)
    red_records = []
    leaf_records = []

    def emit_node(old_id: str, new_target: str, parent_mod: str, parent_field: str, path: list[tuple[int, int]]):
        if old_id in leaves:
            n_clauses, n_steps, raw_assign = leaves[old_id]
            leaf_records.append({
                "new_target": new_target, "old_id": old_id,
                "path": path, "n_clauses": n_clauses, "n_steps": n_steps,
            })
            return
        v0 = splits[old_id]
        c1, c2 = old_id + ".R1.H1", old_id + ".R1.H2"  # c1: v0=1, c2: v0=0
        r_target = new_target + ".R1"
        r_mod = "R_" + r_target.replace(".", "_")
        j_names = [f"j{i}" for i in range(len(path))]
        j_str = (" " + " ".join(j_names)) if j_names else ""
        intro_seen = " _seen" if j_names else ""

        c1_is_split = c1 in splits
        c2_is_split = c2 in splits
        children = []  # (hk_idx, old_child, child_path)
        if c1_is_split and c2_is_split:
            v1, v2 = splits[c1], splits[c2]
            children = [
                (1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]),
                (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]),
                (3, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]),
                (4, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)]),
            ]
            body = [
                f"  intro h1 h2 h3 h4 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{intro_seen}{j_str}",
                f"  by_cases bc0 : {pred_expr(v0)}",
                f"  · by_cases bc1 : {pred_expr(v1)}",
                f"    · exact h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc1",
                f"    · exact h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc1",
                f"  · by_cases bc2 : {pred_expr(v2)}",
                f"    · exact h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc2",
                f"    · exact h4 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc2",
            ]
        elif c1_is_split:
            v1 = splits[c1]
            children = [
                (1, c1 + ".R1.H1", path + [(v0, 1), (v1, 1)]),
                (2, c1 + ".R1.H2", path + [(v0, 1), (v1, 0)]),
                (3, c2, path + [(v0, 0)]),
            ]
            body = [
                f"  intro h1 h2 h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{intro_seen}{j_str}",
                f"  by_cases bc0 : {pred_expr(v0)}",
                f"  · by_cases bc1 : {pred_expr(v1)}",
                f"    · exact h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc1",
                f"    · exact h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc1",
                f"  · exact h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0",
            ]
        elif c2_is_split:
            v2 = splits[c2]
            children = [
                (1, c1, path + [(v0, 1)]),
                (2, c2 + ".R1.H1", path + [(v0, 0), (v2, 1)]),
                (3, c2 + ".R1.H2", path + [(v0, 0), (v2, 0)]),
            ]
            body = [
                f"  intro h1 h2 h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{intro_seen}{j_str}",
                f"  by_cases bc0 : {pred_expr(v0)}",
                f"  · exact h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0",
                f"  · by_cases bc2 : {pred_expr(v2)}",
                f"    · exact h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc2",
                f"    · exact h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0 bc2",
            ]
        else:
            children = [
                (1, c1, path + [(v0, 1)]),
                (2, c2, path + [(v0, 0)]),
            ]
            body = [
                f"  intro h1 h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{intro_seen}{j_str}",
                f"  by_cases bc0 : {pred_expr(v0)}",
                f"  · exact h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0",
                f"  · exact h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_str} bc0",
            ]

        h_defs = []
        for k, _, cpath in children:
            h_defs.append(f"def H{k} : Prop :=\n{hyp_prop(ports_str, cpath)}")
        sig = " → ".join(f"H{k}" for k, _, _ in children) + f" → OMA.{parent_mod}.{parent_field}"
        code = "\n".join([
            f"import OMAReductions.{parent_mod}",
            "import Mathlib",
            f"namespace OMA.{r_mod}",
            *h_defs,
            f"theorem main : {sig} := by",
            *body,
            f"end OMA.{r_mod}",
        ]) + "\n"
        out_p = red_dir / f"{r_target}.lean"
        out_p.write_text(code)
        red_records.append({
            "target": r_target, "arity": len(children),
            "bytes": out_p.stat().st_size,
            "sha256": hashlib.sha256(out_p.read_bytes()).hexdigest(),
        })
        for k, oc, cpath in children:
            emit_node(oc, f"{r_target}.H{k}", r_mod, f"H{k}", cpath)

    r1_mod = "R_" + R1_ROOT.replace(".", "_")
    parent_field = new_root_target.split(".")[-1]
    emit_node(old_root, new_root_target, r1_mod, parent_field, [])
    summary = {
        "donor": name, "root_target": new_root_target,
        "reduction_count": len(red_records), "leaf_count": len(leaf_records),
        "max_red_bytes": max(r["bytes"] for r in red_records),
        "total_red_bytes": sum(r["bytes"] for r in red_records),
        "reductions": red_records, "leaves": leaf_records,
    }
    (out_dir / f"{name.lower()}_4way_map.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{name}: emitted {len(red_records)} 4-way reductions (max {summary["max_red_bytes"]} B, total {summary["total_red_bytes"]:,} B) + mapped {len(leaf_records)} leaves")

build_tree("F61", WORK / "f61_plan.txt", "H1", R1_ROOT + ".H2", "[0, 12, 48, 61]", COL / "f61")
build_tree("ZH5", WORK / "zh5_plan.txt", "H2", R1_ROOT + ".H3", "[0, 12, 31, 47, 48]", COL / "zh5")
