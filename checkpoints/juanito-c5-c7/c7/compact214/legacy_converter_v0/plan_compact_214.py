#!/usr/bin/env python3
"""
Reconcile all accepted receipts on checkpoint/juanito-c5-c7 (+ Kai's 25 queued reductions)
against PKG e79ea292 for vseven_delivery214, and compute the exact compact whole-root
repacking plan (collapsing 0-accepted pending subtrees <= 70,000 steps into single OMA proofs).
"""
import json, re, subprocess
from pathlib import Path

WT = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/wt_compact")
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")

# Load PKG cases
cases = json.loads((PKG / "cases.json").read_text())

# Load dependency tree & original submission accepted index / kai queue
orig_dir = WT / "checkpoints/juanito-c5-c7/c7/original_submission"
dep_tree_path = Path("/workspace/snake-in-the-box-q7/c7_original_submission_work/c7_dependency_tree.json")
dep_tree = json.loads(dep_tree_path.read_text()) if dep_tree_path.exists() else None

# Scan ALL accepted verdicts currently on checkpoint/juanito-c5-c7
c7_dir = WT / "checkpoints/juanito-c5-c7/c7"
accepted_keys = set()
accepted_targets = set()

# 1. Check original_submission ACCEPTED_SOURCES_AND_RECEIPTS.tsv if present
tsv = orig_dir / "ACCEPTED_SOURCES_AND_RECEIPTS.tsv"
if tsv.exists():
    for line in tsv.read_text().splitlines()[1:]:
        parts = line.split("\t")
        if len(parts) >= 3:
            accepted_keys.add(parts[0])
            accepted_targets.add(parts[1])

# 2. Scan all verdict.json files under c7/ (including freshly pushed Sprint 19 batches!)
for vp in c7_dir.rglob("verdict.json"):
    try:
        v = json.loads(vp.read_text())
        if v.get("verdict") == "accepted":
            # directory name is often the key
            k = vp.parent.name
            if k in cases:
                accepted_keys.add(k)
                accepted_targets.add(cases[k]["target"])
            elif v.get("problem"):
                accepted_targets.add(v["problem"])
    except Exception:
        pass

# 3. Also scan local accepted store4 directory (in case worker accepted leaves not yet pushed)
local_acc = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/c7_store4_pipeline/accepted")
if local_acc.exists():
    for d in local_acc.iterdir():
        vp = d / "verdict.json"
        if vp.exists() and d.name in cases:
            try:
                if json.loads(vp.read_text()).get("verdict") == "accepted":
                    accepted_keys.add(d.name)
                    accepted_targets.add(cases[d.name]["target"])
            except Exception:
                pass

# Map target -> key for all PKG cases
target_to_key = {c["target"]: k for k, c in cases.items()}
for t in list(accepted_targets):
    if t in target_to_key:
        accepted_keys.add(target_to_key[t])

# Load Kai's 25 queued reductions from ROOT_PRIORITY.json or DEPENDENCY_TREE_SUMMARY
kai_queued = set()
rp_path = orig_dir / "ROOT_PRIORITY.json"
if rp_path.exists():
    rp = json.loads(rp_path.read_text())
    for k in rp.get("excluded_kai_queued_reductions", []):
        kai_queued.add(k)

# Build parent -> children map for vseven_delivery214
children = {}
for k, c in cases.items():
    if not k.startswith("vseven_delivery214"):
        continue
    if k == "vseven_delivery214":
        continue
    pk = k[:-1]
    if pk not in cases:
        t = c["target"][:-3] if c["target"].endswith(".R1") else c["target"]
        pk = target_to_key.get(t.rsplit(".H", 1)[0])
    if pk:
        children.setdefault(pk, []).append(k)
for pk in children:
    children[pk].sort()

# Fast step count estimate for each pending leaf (count Replay.Compact.unpack n args)
leaf_steps = {}
def get_leaf_steps(k):
    if k in leaf_steps:
        return leaf_steps[k]
    p = PKG / cases[k]["file"]
    txt = p.read_text()
    oks = re.findall(r'theorem ok\d+ : fits \(run (\d+) ', txt)
    st = sum(int(x) for x in oks) if oks else 1
    leaf_steps[k] = st
    return st

# Compute subtree stats bottom-up
stats = {}
def analyze(k):
    c = cases[k]
    is_leaf = (c["subgoals"] == 0)
    is_acc = (k in accepted_keys)
    is_kai = (k in kai_queued)
    if is_leaf:
        st = 0 if is_acc else get_leaf_steps(k)
        s = {
            "is_leaf": True, "accepted": is_acc, "kai_queued": is_kai,
            "acc_leaves": 1 if is_acc else 0,
            "pend_leaves": 0 if is_acc else 1,
            "acc_reds": 0, "pend_reds": 0, "kai_reds": 0,
            "pend_steps": st,
        }
        stats[k] = s
        return s
    ch = children.get(k, [])
    cs = [analyze(ck) for ck in ch]
    s = {
        "is_leaf": False, "accepted": is_acc, "kai_queued": is_kai,
        "acc_leaves": sum(x["acc_leaves"] for x in cs),
        "pend_leaves": sum(x["pend_leaves"] for x in cs),
        "acc_reds": (1 if is_acc else 0) + sum(x["acc_reds"] for x in cs),
        "pend_reds": (0 if (is_acc or is_kai) else 1) + sum(x["pend_reds"] for x in cs),
        "kai_reds": (1 if is_kai else 0) + sum(x["kai_reds"] for x in cs),
        "pend_steps": sum(x["pend_steps"] for x in cs),
        "children": ch,
    }
    stats[k] = s
    return s

root_s = analyze("vseven_delivery214")
print("=== vseven_delivery214 RECONCILED STATUS ===")
print(json.dumps({k: v for k, v in root_s.items() if k != "children"}, indent=2))

# Show top-level pending subtrees
print("\n=== TOP SUBTREES OF 214 ===")
for sub in ["vseven_delivery2144", "vseven_delivery2143", "vseven_delivery2142", "vseven_delivery2141"]:
    s = stats[sub]
    print(f"  {sub}: pend_leaves={s['pend_leaves']} acc_leaves={s['acc_leaves']} pend_reds={s['pend_reds']} kai_reds={s['kai_reds']} pend_steps={s['pend_steps']:,}")

# Compute compact repacking plan at MAX_STEPS = 60,000 (safe margin under 85,174 / 500 KB)
# Also test MAX_STEPS = 70,000 and 50,000
for MAX_STEPS in [50000, 65000, 75000]:
    compact_roots = []   # completely pending subtrees collapsed into 1 compact proof file
    single_leaves = []   # pending single leaves whose parent has accepted siblings
    kept_reds = []       # pending reductions that must still be verified (above compact_roots or mixed)

    def plan(k):
        s = stats[k]
        if s["pend_leaves"] == 0 and s["pend_reds"] == 0:
            return
        if s["is_leaf"]:
            if not s["accepted"]:
                single_leaves.append((k, s["pend_steps"]))
            return
        # Can we collapse entire subtree k into ONE compact proof?
        # Condition: 0 accepted leaves AND 0 accepted/kai reductions in subtree, AND pend_steps <= MAX_STEPS
        if s["acc_leaves"] == 0 and s["acc_reds"] == 0 and s["kai_reds"] == 0 and s["pend_steps"] <= MAX_STEPS:
            compact_roots.append((k, s["pend_leaves"], s["pend_reds"], s["pend_steps"]))
            return
        # Otherwise, keep reduction k (if pending and not kai_queued) and recurse on children
        if not s["accepted"] and not s["kai_queued"]:
            kept_reds.append(k)
        for ck in s.get("children", []):
            plan(ck)

    plan("vseven_delivery214")
    total_files = len(compact_roots) + len(single_leaves) + len(kept_reds)
    est_sec = sum(25 + st * 0.0012 for _, _, _, st in compact_roots) + len(single_leaves) * 35 + len(kept_reds) * 15
    print(f"\n=== PLAN MAX_STEPS={MAX_STEPS:,} ===")
    print(f"  compact_whole_roots : {len(compact_roots)} (covering {sum(x[1] for x in compact_roots)} leaves + {sum(x[2] for x in compact_roots)} eliminated reductions, {sum(x[3] for x in compact_roots):,} steps)")
    print(f"  single_leaves       : {len(single_leaves)} (mixed-parent leftovers, {sum(x[1] for x in single_leaves):,} steps)")
    print(f"  kept_parent_reds    : {len(kept_reds)} (eliminated {root_s['pend_reds'] - len(kept_reds)} of {root_s['pend_reds']} pending reductions!)")
    print(f"  TOTAL FILES TO CHECK: {total_files} (down from {root_s['pend_leaves'] + root_s['pend_reds']}!)")
    print(f"  ESTIMATED SINGLE-SLOT TIME: {est_sec/60:.1f} min ({est_sec/3600:.2f} h)")

    if MAX_STEPS == 65000:
        plan_obj = {
            "max_steps": MAX_STEPS,
            "reconciled": {k: v for k, v in root_s.items() if k != "children"},
            "compact_roots": [{"key": k, "target": cases[k]["target"], "leaves_covered": nl, "reds_eliminated": nr, "raw_steps": st} for k, nl, nr, st in compact_roots],
            "single_leaves": [{"key": k, "target": cases[k]["target"], "raw_steps": st} for k, st in single_leaves],
            "kept_reds": [{"key": k, "target": cases[k]["target"]} for k in kept_reds],
            "kai_queued_excluded": sorted(kai_queued),
        }
        (WORK / "compact_214_plan.json").write_text(json.dumps(plan_obj, indent=2) + "\n")
        print("  Top 15 compact roots:")
        for k, nl, nr, st in sorted(compact_roots, key=lambda x: -x[1])[:15]:
            print(f"    {k}: {nl} leaves, {nr} reds eliminated, {st:,} raw steps")
