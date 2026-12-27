#!/usr/bin/env python3
"""
Generate & officially lint ALL compact whole-root replacement proofs for remaining 214.
If any emitted compact root exceeds MAX_BYTES (500,000 B), automatically split at its children.
Zero Lean invocations here (pure emit + tools/lint.py); writes compact_214_replacement_manifest.json.
"""
import json
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_compact_emission_work")
import emit_compact_214 as ec

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
OUT_DIR = WORK / "compact_214_generated"
OUT_DIR.mkdir(parents=True, exist_ok=True)
PLAN = json.loads((WORK / "compact_214_plan.json").read_text())
LINT_PY = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/lean_env/oma_local_26b4f6bc/tools/lint.py")
MAX_BYTES = 500_000

def lint_file(p: Path) -> tuple[int, str]:
    r = subprocess.run([sys.executable, str(LINT_PY), "--code", str(p)], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()

t0 = time.monotonic()
cases = json.loads((ec.PKG / "cases.json").read_text())
plan_entries = PLAN

emitted = []
kept_extra_reds = []
extra_single_leaves = []
lint_failures = []

def children_of(k: str):
    return [f"{k}{i}" for i in range(1, 10) if f"{k}{i}" in cases]

def emit_or_split(root_key: str):
    c = cases[root_key]
    if not children_of(root_key):
        extra_single_leaves.append(root_key)
        return
    out_path = OUT_DIR / f"{root_key}.lean"
    try:
        info = ec.emit_compact_root(root_key, cases, out_path)
        info["path"] = str(out_path)
    except Exception as e:
        print(f"ERROR emitting {root_key}: {e}", flush=True)
        kept_extra_reds.append(root_key)
        for ch in children_of(root_key):
            emit_or_split(ch)
        return
    if info["bytes"] > MAX_BYTES:
        print(f"SPLIT {root_key}: {info['bytes']} B > {MAX_BYTES} B -> splitting into {len(children_of(root_key))} children", flush=True)
        out_path.unlink(missing_ok=True)
        kept_extra_reds.append(root_key)
        for ch in children_of(root_key):
            emit_or_split(ch)
        return
    rc, msg = lint_file(out_path)
    info["lint_rc"] = rc
    if rc != 0:
        info["lint_msg"] = msg[:500]
        lint_failures.append((root_key, msg[:300]))
    emitted.append(info)

roots = plan_entries["compact_roots"]
print(f"Emitting + linting {len(roots)} compact roots...", flush=True)
for idx, r in enumerate(roots, 1):
    emit_or_split(r["key"])
    if idx % 25 == 0 or idx == len(roots):
        print(f"  [{idx}/{len(roots)}] emitted={len(emitted)} splits={len(kept_extra_reds)} lint_fail={len(lint_failures)} elapsed={time.monotonic()-t0:.1f}s", flush=True)

# Prioritize 2143 -> 2142 -> 2141, smaller bytes first within each bucket
def sort_key(x):
    k = x["key"]
    bucket = 0 if k.startswith("vseven_delivery2143") else (1 if k.startswith("vseven_delivery2142") else 2)
    return (bucket, x["bytes"])

emitted.sort(key=sort_key)
max_b = max((x["bytes"] for x in emitted), default=0)
tot_leaves = sum(x["leaves_covered"] for x in emitted)
tot_steps = sum(x["total_live_steps"] for x in emitted)

manifest = {
    "generated_at_epoch": int(time.time()),
    "max_bytes_limit": MAX_BYTES,
    "official_limit": 524288,
    "compact_roots_count": len(emitted),
    "leaves_covered_by_compact_roots": tot_leaves,
    "total_live_steps": tot_steps,
    "max_file_bytes": max_b,
    "lint_failures_count": len(lint_failures),
    "lint_failures": lint_failures,
    "split_extra_reductions": kept_extra_reds,
    "split_extra_single_leaves": extra_single_leaves,
    "plan_single_leaves": plan_entries["single_leaves"],
    "plan_kept_reductions": plan_entries["kept_reds"],
    "compact_roots": emitted,
}
(WORK / "compact_214_replacement_manifest.json").write_text(json.dumps(manifest, indent=2))
print(json.dumps({
    "compact_roots_count": len(emitted),
    "leaves_covered": tot_leaves,
    "total_live_steps": tot_steps,
    "max_file_bytes": max_b,
    "lint_failures": len(lint_failures),
    "splits": len(kept_extra_reds),
    "elapsed_sec": round(time.monotonic() - t0, 1),
}, indent=2))
