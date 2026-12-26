#!/usr/bin/env python3
"""Deep structural + parent-child + naming + forbidden-token audit of delivery_c5_closure."""
import json, re, sys
from pathlib import Path
from collections import defaultdict

ROOT = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/delivery_c5_closure")
REPO = Path("/workspace/snake-in-the-box-q7/git_delivery_branch")
cases = json.loads((REPO / "checkpoints/q7-terminal/cases.json").read_text())

all_files = sorted(ROOT.rglob("*.lean"))
by_stem = {}
dups = []
for f in all_files:
    stem = f.stem
    if stem in by_stem:
        dups.append((stem, str(by_stem[stem]), str(f)))
    by_stem[stem] = f

print(f"Total .lean files: {len(all_files)}, unique stems: {len(by_stem)}, duplicates: {len(dups)}")

# Preload external parents that are valid roots outside delivery_c5_closure
external_parents = {
    "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1": {"H4"},
}
# Add square5_delivery3* parents from cases.json
sq3_parents = [
    ("square5_delivery31144", 3), ("square5_delivery31144", 4), ("square5_delivery31144", 2),
    ("square5_delivery3114414", 4),
    ("square5_delivery31144143", 3), ("square5_delivery31144143", 4), ("square5_delivery31144143", 2),
    ("square5_delivery31", 2), ("square5_delivery31", 3), ("square5_delivery31", 4),
    ("square5_delivery3", 2), ("square5_delivery3", 3), ("square5_delivery3", 4),
]
for pname, hnum in sq3_parents:
    pt = cases[pname]["target"] + ".R1"
    external_parents.setdefault(pt, set()).add(f"H{hnum}")

violations = []
parent_children_needed = defaultdict(set)  # parent_stem -> set of Hk required
provided_targets = set()  # (parent_stem, Hk) provided by files in delivery_c5_closure

max_sz = 0
max_hyp = 0
n_red = 0
n_leaf = 0

for stem, f in by_stem.items():
    b = f.read_bytes()
    sz = len(b)
    if sz > max_sz: max_sz = sz
    if sz > 524288:
        violations.append((stem, "SIZE", sz))
    txt = b.decode("utf-8")
    # Forbidden tokens including native_decide
    m_forb = re.search(r"\b(sorry|admit|axiom|native_decide)\b", txt)
    if m_forb:
        violations.append((stem, "FORBIDDEN", m_forb.group(1)))
    # Imports
    imports = [ln.strip() for ln in txt.splitlines() if ln.startswith("import ")]
    if len(imports) != 2 or imports[1] != "import Mathlib" or not imports[0].startswith("import OMAReductions.R_"):
        violations.append((stem, "IMPORTS", imports))
    imp_ns = imports[0][len("import OMAReductions.R_"):]

    # Check namespace & theorem main target
    is_red = stem.endswith(".R1")
    if is_red:
        n_red += 1
        m_ns = re.search(r"^namespace OMA\.R_(\S+)", txt, re.M)
        if not m_ns or m_ns.group(1) != stem.replace(".", "_"):
            violations.append((stem, "NS_MISMATCH", m_ns.group(1) if m_ns else None))
        hyps = re.findall(r"def H(\d+) : Prop :=(.*?)(?=\ndef H|\ntheorem main)", txt, re.S)
        if not (2 <= len(hyps) <= 4):
            violations.append((stem, "HYP_COUNT", len(hyps)))
        for hnum_s, hbody in hyps:
            hl = len(hbody.strip())
            if hl > max_hyp: max_hyp = hl
            if hl > 2000:
                violations.append((stem, "HYP_LEN", hl))
            parent_children_needed[stem].add(f"H{hnum_s}")
        m_main = re.search(r"theorem main : (?:H\d+ → )+OMA\.R_(\S+)\.(H\d+) := by", txt)
        if not m_main:
            violations.append((stem, "BAD_RED_MAIN"))
        else:
            t_ns, t_h = m_main.group(1), m_main.group(2)
            if t_ns != imp_ns:
                violations.append((stem, "IMP_TARGET_MISMATCH", imp_ns, t_ns))
            # derive parent_stem from stem (strip .Hk.R1)
            m_st = re.match(r"^(.*)\.(H\d+)\.R1$", stem)
            if not m_st:
                violations.append((stem, "BAD_RED_STEM"))
            else:
                p_stem, p_h = m_st.group(1), m_st.group(2)
                if p_stem.replace(".", "_") != t_ns or p_h != t_h:
                    violations.append((stem, "STEM_TARGET_MISMATCH", p_stem, p_h, t_ns, t_h))
                provided_targets.add((p_stem, p_h))
    else:
        n_leaf += 1
        m_main = re.search(r"theorem main : OMA\.R_(\S+)\.(H\d+) := by", txt)
        if not m_main:
            violations.append((stem, "BAD_LEAF_MAIN"))
        else:
            t_ns, t_h = m_main.group(1), m_main.group(2)
            if t_ns != imp_ns:
                violations.append((stem, "IMP_TARGET_MISMATCH", imp_ns, t_ns))
            m_st = re.match(r"^(.*)\.(H\d+)$", stem)
            if not m_st:
                violations.append((stem, "BAD_LEAF_STEM"))
            else:
                p_stem, p_h = m_st.group(1), m_st.group(2)
                if p_stem.replace(".", "_") != t_ns or p_h != t_h:
                    violations.append((stem, "STEM_TARGET_MISMATCH", p_stem, p_h, t_ns, t_h))
                provided_targets.add((p_stem, p_h))

# Check tree completeness: every needed (parent, Hk) must be provided, EXCEPT known open slack-3 H4 singletons
missing_children = []
for p_stem, hset in sorted(parent_children_needed.items()):
    for hk in sorted(hset):
        if (p_stem, hk) not in provided_targets:
            missing_children.append((p_stem, hk))

# Check every provided target's parent is either in by_stem or in external_parents
orphan_targets = []
for p_stem, hk in sorted(provided_targets):
    if p_stem in by_stem:
        if hk not in parent_children_needed[p_stem]:
            orphan_targets.append((p_stem, hk, "NOT_IN_PARENT_HYPS"))
    elif p_stem in external_parents:
        if hk not in external_parents[p_stem]:
            orphan_targets.append((p_stem, hk, "NOT_IN_EXT_PARENT"))
    else:
        orphan_targets.append((p_stem, hk, "UNKNOWN_PARENT"))

print(f"Reductions: {n_red}, Leaves: {n_leaf}, Max size: {max_sz} B, Max hyp: {max_hyp} chars")
print(f"Structural violations: {len(violations)}")
if violations:
    for v in violations[:15]: print("  VIOL:", v)
print(f"Missing children (unclosed hypotheses): {len(missing_children)}")
for mc in missing_children:
    print("  OPEN:", mc[0], mc[1])
print(f"Orphan targets: {len(orphan_targets)}")
if orphan_targets:
    for o in orphan_targets[:15]: print("  ORPHAN:", o)
