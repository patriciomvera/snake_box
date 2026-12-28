#!/usr/bin/env python3
"""Publish C5.H2.H1 collective checkpoint to /tmp/_pubK/checkpoints/juanito-c5-c7/c5_h2_h1/."""
import hashlib, json, shutil
from datetime import datetime, timezone
from pathlib import Path

COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
DST = Path("/tmp/_pubK/checkpoints/juanito-c5-c7/c5_h2_h1")
R1 = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1"

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

if DST.exists():
    shutil.rmtree(DST)
for sub in ["reductions", "proofs", "receipts/root_R1", "receipts/f61_R1", "receipts/zh5_R1", "f61", "zh5", "scripts"]:
    (DST / sub).mkdir(parents=True, exist_ok=True)

# Copy verified root_R1 + geometry proof root_R1_H1 + F61/ZH5 4-way root reductions
shutil.copy2(COL / "reductions" / f"{R1}.lean", DST / "reductions" / f"{R1}.lean")
shutil.copy2(COL / "proofs" / f"{R1}.H1.lean", DST / "proofs" / f"{R1}.H1.lean")
shutil.copy2(COL / "f61/reductions" / f"{R1}.H2.R1.lean", DST / "reductions" / f"{R1}.H2.R1.lean")
shutil.copy2(COL / "zh5/reductions" / f"{R1}.H3.R1.lean", DST / "reductions" / f"{R1}.H3.R1.lean")

# Copy receipts
for rname in ["root_R1", "f61_R1", "zh5_R1"]:
    for f in (COL / "receipts" / rname).glob("*"):
        if f.is_file():
            shutil.copy2(f, DST / "receipts" / rname / f.name)
if (COL / "receipts/root_R1_H1/metrics.json").exists():
    (DST / "receipts/root_R1_H1").mkdir(parents=True, exist_ok=True)
    for f in (COL / "receipts/root_R1_H1").glob("*"):
        if f.is_file():
            shutil.copy2(f, DST / "receipts/root_R1_H1" / f.name)

# Copy 4-way maps and reproducible scripts
shutil.copy2(COL / "f61/f61_4way_map.json", DST / "f61/f61_4way_map.json")
shutil.copy2(COL / "zh5/zh5_4way_map.json", DST / "zh5/zh5_4way_map.json")
for s in ["build_c5_h2_h1_root.py", "emit_4way_trees.py", "check_c5_node.py"]:
    shutil.copy2(COL / "scripts" / s, DST / "scripts" / s)

m_r1 = json.loads((DST / "receipts/root_R1/metrics.json").read_text())
m_h1_path = DST / "receipts/root_R1_H1/metrics.json"
m_h1 = json.loads(m_h1_path.read_text()) if m_h1_path.exists() else None
f61_map = json.loads((DST / "f61/f61_4way_map.json").read_text())
zh5_map = json.loads((DST / "zh5/zh5_4way_map.json").read_text())

manifest = {
    "schema": "c5_h2_h1_collective_v1",
    "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%f")[:-3] + "Z",
    "checker_pin": "26b4f6bc54ca49aa93a9f51111849daac01d9519",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
    "zero_sat_search": True,
    "root_assembler": {
        "target": R1,
        "path": f"reductions/{R1}.lean",
        "bytes": m_r1["bytes"],
        "sha256": m_r1["sha256"],
        "verdict": m_r1["verdict"],
        "elapsed_sec": m_r1["elapsed_sec"],
        "peak_tree_rss_mib": m_r1["peak_tree_rss_mib"],
        "axioms": m_r1["axioms"],
        "shared_theorem_only_namespace": "C5H2H1Shared",
        "hypotheses": {
            "H1": "Geometry cut proof (Map1231 + Map1221 + Map127)",
            "H2": "F61 ([0, 12, 48, 61] -> False)",
            "H3": "ZH5 ([0, 12, 31, 47, 48] -> False)",
            "H4": "square5 ([21, 31] with 60) or 15 residual pairs (traces missing; preserved untouched)",
        },
    },
    "geometry_cut_H1": {
        "target": f"{R1}.H1",
        "path": f"proofs/{R1}.H1.lean",
        "bytes": (DST / "proofs" / f"{R1}.H1.lean").stat().st_size,
        "sha256": sha256_file(DST / "proofs" / f"{R1}.H1.lean"),
        "status": m_h1["verdict"] if m_h1 else "IN_PROGRESS_LOCAL_CHECK_26B4F6BC",
        "metrics": m_h1,
    },
    "donors_4way_collapsed": {
        "F61": {
            "root_target": f"{R1}.H2",
            "root_reduction": f"reductions/{R1}.H2.R1.lean",
            "root_reduction_bytes": (DST / "reductions" / f"{R1}.H2.R1.lean").stat().st_size,
            "root_reduction_sha256": sha256_file(DST / "reductions" / f"{R1}.H2.R1.lean"),
            "root_lint": "ok",
            "binary_splits_original": 1590,
            "four_way_reductions": f61_map["reduction_count"],
            "leaves": f61_map["leaf_count"],
            "max_reduction_bytes": f61_map["max_red_bytes"],
        },
        "ZH5": {
            "root_target": f"{R1}.H3",
            "root_reduction": f"reductions/{R1}.H3.R1.lean",
            "root_reduction_bytes": (DST / "reductions" / f"{R1}.H3.R1.lean").stat().st_size,
            "root_reduction_sha256": sha256_file(DST / "reductions" / f"{R1}.H3.R1.lean"),
            "root_lint": "ok",
            "binary_splits_original": 2305,
            "four_way_reductions": zh5_map["reduction_count"],
            "leaves": zh5_map["leaf_count"],
            "max_reduction_bytes": zh5_map["max_red_bytes"],
        },
    },
}
(DST / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")

lines = []
for p in sorted(DST.rglob("*")):
    if p.is_file() and p.name != "SHA256SUMS":
        lines.append(f"{sha256_file(p)}  {p.relative_to(DST)}")
(DST / "SHA256SUMS").write_text("\n".join(lines) + "\n")
print(f"Staged {len(lines)} files to {DST}")
