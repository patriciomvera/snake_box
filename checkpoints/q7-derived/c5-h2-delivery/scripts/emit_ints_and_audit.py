#!/usr/bin/env python3
"""Emit internal split reductions for all already-emitted trees and run 100% strict verification."""
import json, re, hashlib, time
from pathlib import Path
from emit_c5_h4_sq3 import emit_h4_decomposition, DAG_DIR, OUT_ROOT, REPO, WORK

t0 = time.time()
_, singleton_targets = emit_h4_decomposition()
cases = json.loads((REPO / "checkpoints/q7-terminal/cases.json").read_text())

def emit_internals_only(name, parent_stem, h_idx, out_dir, base_hyp_body, extra_units):
    plan_path = DAG_DIR / f"{name}.plan.txt"
    splits = {}
    for ln in plan_path.read_text().splitlines():
        if ln.startswith("SPLIT "):
            parts = ln.split(); splits[parts[1]] = int(parts[2])
    if not splits:
        return 0, 0
    base_head = re.sub(r"\s*False\s*$", "", base_hyp_body.rstrip())
    u_intro = (" " + " ".join(f"u{k}" for k in range(len(extra_units)))) if extra_units else ""
    def hyp_with_path(path):
        items = ",".join(
            f"({(var-1)%64},{'true' if (var-1)//64==0 else 'false'},{'true' if val==1 else 'false'})"
            for var, val in reversed(path)
        )
        return base_head + f"\n  (∀ z ∈ ([{items}] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False"

    cnt = 0; max_h = 0
    def rec(nid, path):
        nonlocal cnt, max_h
        if nid not in splits: return
        var = splits[nid]
        col = (var - 1) % 64; lay = (var - 1) // 64; bstr = "true" if lay == 0 else "false"
        h1b = hyp_with_path(path + [(var, 1)])
        h2b = hyp_with_path(path + [(var, 0)])
        assert len(h1b) <= 2000 and len(h2b) <= 2000, f"Hyp > 2000 in {nid}: {len(h1b)}, {len(h2b)}"
        max_h = max(max_h, len(h1b), len(h2b))
        if nid == name:
            p_stem = parent_stem; h_i = h_idx; m_stem = f"{p_stem}.H{h_i}.R1"
        else:
            rel = nid[len(name):]
            h_i = 1 if rel.endswith("H1") else 2
            p_stem = f"{parent_stem}.H{h_idx}{rel[:-3]}"
            m_stem = f"{parent_stem}.H{h_idx}{rel}.R1"
        p_ns = p_stem.replace(".", "_"); m_ns = m_stem.replace(".", "_")
        j_arg = " jall" if path else ""
        ext_t = (
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun _ => rfl, fun _ => en⟩; · exact jall z hmem"
            if path else
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun _ => rfl, fun _ => en⟩; · exact False.elim (List.not_mem_nil hmem)"
        )
        ext_f = (
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩; · exact jall z hmem"
            if path else
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩; · exact False.elim (List.not_mem_nil hmem)"
        )
        src = (
            f"import OMAReductions.R_{p_ns}\nimport Mathlib\n\nnamespace OMA.R_{m_ns}\n\n"
            + f"def H1 : Prop :=\n{h1b}\n\ndef H2 : Prop :=\n{h2b}\n\n"
            + f"theorem main : H1 → H2 → OMA.R_{p_ns}.H{h_i} := by\n"
            + f"  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro}{j_arg}\n"
            + f"  by_cases en : ∃ i, q i = (fun h : Fin 6 => ({col} : Nat).testBit h.val) ∧ (s i == s 0) = {bstr}\n"
            + f"  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro} ({ext_t})\n"
            + f"  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro} ({ext_f})\n\n"
            + f"end OMA.R_{m_ns}\n"
        )
        (out_dir / f"{m_stem}.lean").write_text(src)
        cnt += 1
        rec(f"{nid}.R1.H1", path + [(var, 1)])
        rec(f"{nid}.R1.H2", path + [(var, 0)])
    rec(name, [])
    return cnt, max_h

sq3_trees = [
    ("square5_delivery312", "square5_delivery31", 2),
    ("square5_delivery313", "square5_delivery31", 3),
    ("square5_delivery314", "square5_delivery31", 4),
    ("square5_delivery32", "square5_delivery3", 2),
    ("square5_delivery33", "square5_delivery3", 3),
    ("square5_delivery34", "square5_delivery3", 4),
]
for child, parent, hnum in sq3_trees:
    p_target = cases[parent]["target"]
    src_p = (Path("/workspace/snake-in-the-box-q7/c5_recon/deep") / f"{parent}.lean").read_text()
    m = re.search(rf"def H{hnum} : Prop :=(.*?)(?=\ndef H|\ntheorem main)", src_p, re.S)
    body = m.group(1).strip()
    units = []
    for lm in re.finditer(r"\(\(∃ i, q i = \(fun h : Fin 6 => \((\d+) : Nat\)\.testBit h\.val\) ∧ s i (=|≠) s 0\) ↔ (True|False)\)", body):
        col_s, eq_s, tf_s = int(lm.group(1)), lm.group(2), lm.group(3)
        var = 1 + col_s + (0 if eq_s == "=" else 64)
        units.append(var if tf_s == "True" else -var)
    cnt, mh = emit_internals_only(child, f"{p_target}.R1", hnum, OUT_ROOT / "sq3_missing", body, units)
    print(f"INT {child:22s}: {cnt:4d} reductions (max_hyp={mh})")

for pa, pb in [(21, 26), (21, 41), (31, 37), (21, 11), (31, 35), (21, 42)]:
    name = f"H4_S1_{pa}_{pb}"
    p_stem, h_idx, ports, base_hyp = singleton_targets[(pa, pb)]
    cnt, mh = emit_internals_only(name, p_stem, h_idx, OUT_ROOT / "h4" / "trees" / name, base_hyp, [])
    print(f"INT {name:22s}: {cnt:4d} reductions (max_hyp={mh})")

# Full strict audit of EVERY SINGLE .lean file in delivery_c5_closure!
all_files = sorted(OUT_ROOT.rglob("*.lean"))
max_sz = 0; max_hyp = 0; n_red = 0; n_leaf = 0; bad = []
for f in all_files:
    b = f.read_bytes()
    sz = len(b)
    max_sz = max(max_sz, sz)
    if sz > 524288: bad.append((f.name, "SIZE", sz))
    txt = b.decode("utf-8")
    if re.search(r"\b(sorry|admit|axiom)\b", txt):
        bad.append((f.name, "FORBIDDEN_TOKEN"))
    # Check imports: only OMAReductions.R_... and Mathlib
    for ln in txt.splitlines():
        if ln.startswith("import "):
            if not (ln.startswith("import OMAReductions.R_") or ln == "import Mathlib"):
                bad.append((f.name, "BAD_IMPORT", ln))
    if f.name.endswith(".R1.lean"):
        n_red += 1
        hyps = re.findall(r"def H\d+ : Prop :=(.*?)(?=\ndef H|\ntheorem main)", txt, re.S)
        if not (2 <= len(hyps) <= 4): bad.append((f.name, "HYP_COUNT", len(hyps)))
        for h in hyps:
            hl = len(h.strip())
            max_hyp = max(max_hyp, hl)
            if hl > 2000: bad.append((f.name, "HYP_LEN", hl))
    else:
        n_leaf += 1
        if "theorem main : OMA.R_" not in txt:
            bad.append((f.name, "NO_MAIN"))

print(f"\n=== 100% AUDIT SUMMARY ({time.time()-t0:.2f}s) ===")
print(f"Total .lean files : {len(all_files)} ({n_red} reductions + {n_leaf} leaves)")
print(f"Max file size     : {max_sz} B (limit 524,288 B)")
print(f"Max hyp length    : {max_hyp} chars (limit 2,000 chars)")
print(f"Audit violations  : {len(bad)}")
if bad: print("FIRST 10 VIOLATIONS:", bad[:10])
