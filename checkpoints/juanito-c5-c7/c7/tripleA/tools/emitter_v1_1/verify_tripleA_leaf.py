#!/usr/bin/env python3
"""
Verify TripleA compact leaves using UNCHANGED official checker 26b4f6bc.
Every Lean check runs under flock /tmp/q7_lean_slot.lock and cleans its /tmp dir.
"""
import argparse, fcntl, hashlib, json, os, shutil, subprocess, sys, threading, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
TA = WORK / "tripleA_work"
V22_GATES = WORK / "v22_gates"
W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
OUT = TA / "verified_leaves"
LOCK_FILE = "/tmp/q7_lean_slot.lock"

V22_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"
V22_BASE_REDS = [
    f"reductions/{V22_ROOT}.lean",
    f"reductions/{V22_ROOT}.H2.R1.lean",
]



import re as _re

def check_packed_groups_in_source(text: str) -> dict:
    """Fail-closed source-level check: decode all ReplayFast.packedGroup literals,
    verify every 15-bit token 0 <= t < 32768 and every slot index <= 8191 (count <= 8192),
    and assert exact word roundtrip."""
    matches = _re.findall(r"ReplayFast\.packedGroup\s+(\d+)\s+0x([0-9a-fA-F]+)", text)
    if not matches:
        return {"ok": False, "reason": "no ReplayFast.packedGroup found"}
    MASK = (1 << 60) - 1
    max_slot_seen = 0
    total_tokens = 0
    for d_s, hex_s in matches:
        d = int(d_s)
        n = int(hex_s, 16)
        count = 4 * (1 << d)
        z = n
        rebuilt = 0
        for j in range(count):
            w = z & MASK
            rebuilt |= (w << (60 * j))
            for k in range(4):
                t = (w >> (15 * k)) & 0x7FFF
                if not (0 <= t < 32768):
                    return {"ok": False, "reason": f"token out of 15-bit range: {t}"}
                sl = t >> 2
                if sl >= 8192:
                    return {"ok": False, "reason": f"slot index >= 8192: {sl}"}
                if sl > max_slot_seen:
                    max_slot_seen = sl
                total_tokens += 1
            z >>= 60
        if z != 0 or rebuilt != n:
            return {"ok": False, "reason": "packedGroup word roundtrip mismatch"}
    return {
        "ok": True,
        "groups": len(matches),
        "total_tokens": total_tokens,
        "max_slot_index": max_slot_seen,
        "max_slot_count_le_8192": (max_slot_seen + 1) <= 8192,
        "all_tokens_15bit": True,
        "roundtrip_exact": True,
    }

MAX_OFFICIAL_BYTES = 524288
TARGET_MAX_BYTES = 500000
MAX_CAPACITY_STEPS = 85174
TARGET_MAX_STEPS = 65000
MAX_MEM_GIB = 11.3
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def estimate_mem_gib(live_steps: int) -> float:
    # Conservative linear interpolation from measured 10.3 GiB at 0..1 steps to 11.3 GiB at 85,174 steps
    return round(10.3 + (live_steps / MAX_CAPACITY_STEPS) * 1.0, 2)

def pre_dispatch_guard(target: str, src_path: Path, parent_mod: str, parent_field: str,
                       planner_sub_steps: int | None = None, actual_live_steps: int | None = None) -> dict:
    raw = src_path.read_bytes()
    actual_bytes = len(raw)
    text = raw.decode("utf-8")
    expected_thm = f"theorem OMA.solution : OMA.{parent_mod}.{parent_field} := by"
    exact_target_ok = (text.count(expected_thm) == 1)
    pack_g = check_packed_groups_in_source(text)
    est_mem = estimate_mem_gib(actual_live_steps if actual_live_steps is not None else (planner_sub_steps or 0))
    ok = (
        actual_bytes <= MAX_OFFICIAL_BYTES
        and exact_target_ok
        and (actual_live_steps is None or actual_live_steps <= MAX_CAPACITY_STEPS)
        and est_mem <= MAX_MEM_GIB
        and pack_g["ok"]
    )
    return {
        "ok": ok,
        "actual_bytes": actual_bytes,
        "within_official_524288": actual_bytes <= MAX_OFFICIAL_BYTES,
        "within_target_500000": actual_bytes <= TARGET_MAX_BYTES,
        "planner_sub_steps": planner_sub_steps,
        "actual_live_steps": actual_live_steps,
        "within_capacity_85174": (actual_live_steps is None or actual_live_steps <= MAX_CAPACITY_STEPS),
        "within_target_65000": (actual_live_steps is None or actual_live_steps <= TARGET_MAX_STEPS),
        "estimated_mem_gib": est_mem,
        "within_mem_11_3_gib": est_mem <= MAX_MEM_GIB,
        "exact_target_guard_ok": exact_target_ok,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "packing_guard": pack_g,
    }

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def ancestor_reductions(target: str) -> list[str]:
    parts = target.split(".")
    base_len = len((V22_ROOT + ".H2.R1.H1").split("."))
    anc = []
    for i in range(base_len + 1, len(parts) + 1):
        if parts[i - 1] == "R1":
            anc.append(".".join(parts[:i]))
    return anc

def verify_one(target: str, src_path: Path, cases: dict, leaf_meta: dict | None = None) -> dict:
    out_dir = OUT / target
    if (out_dir / "verdict.json").exists():
        vd = json.loads((out_dir / "verdict.json").read_text())
        if vd.get("verdict") == "accepted":
            return {"target": target, "skipped": True, "verdict": "accepted"}

    guard = None
    if leaf_meta is not None:
        guard = pre_dispatch_guard(
            target, src_path, leaf_meta["parent_mod"], leaf_meta["parent_field"],
            planner_sub_steps=leaf_meta.get("sub_steps"),
            actual_live_steps=leaf_meta.get("actual_live_steps"),
        )
        if not guard["ok"]:
            return {"target": target, "verdict": "aborted_pre_dispatch_guard", "guard": guard}

    tmp = Path(f"/tmp/oma_tal_{hashlib.sha1(target.encode()).hexdigest()[:12]}")
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(O), str(oma)])

    env = os.environ.copy()
    for kk in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
               "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(kk, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, OMA_LINT_MERGED="1", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    # Stage accepted ancestors of vseven_delivery2
    v2 = cases["vseven_delivery2"]
    for rel in list(v2["inputs"]) + [v2["file"]]:
        src = PKG / rel
        dst = oma / "reductions" / src.name
        if not dst.exists():
            dst.write_bytes(src.read_bytes())

    # Stage accepted v22 base reductions
    for prel in V22_BASE_REDS:
        src = V22_GATES / prel
        dst = oma / prel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())

    # Stage ancestor TripleA reductions
    for a in ancestor_reductions(target):
        src = TA / "reductions" / f"{a}.lean"
        dst = oma / "reductions" / f"{a}.lean"
        dst.write_bytes(src.read_bytes())

    # Stage target proof
    dst_rel = f"proofs/{target}.lean"
    (oma / dst_rel).parent.mkdir(parents=True, exist_ok=True); (oma / dst_rel).write_bytes(src_path.read_bytes())

    # Official lint
    lp = subprocess.run([sys.executable, str(oma / "tools/lint.py"), "--code", str(oma / dst_rel)],
                        capture_output=True, text=True, cwd=str(oma))
    verdict_p = tmp / "verdict.json"

    t_wait0 = time.time()
    peak_kb = 0
    with open(LOCK_FILE, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        wait_sec = time.time() - t_wait0
        t0 = time.time()
        proc = subprocess.Popen(["bash", "tools/check.sh", dst_rel, str(verdict_p)],
                                cwd=str(oma), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        stop_ev = threading.Event()
        def mon():
            nonlocal peak_kb
            while not stop_ev.is_set():
                try:
                    tot = 0
                    for pid in os.listdir("/proc"):
                        if not pid.isdigit(): continue
                        try:
                            with open(f"/proc/{pid}/status") as sf:
                                for ln in sf:
                                    if ln.startswith("VmRSS:"):
                                        tot += int(ln.split()[1]); break
                        except Exception:
                            pass
                    if tot > peak_kb: peak_kb = tot
                except Exception:
                    pass
                time.sleep(0.5)
        mt = threading.Thread(target=mon, daemon=True); mt.start()
        out_s, err_s = proc.communicate()
        stop_ev.set(); mt.join(timeout=1)
        elapsed = time.time() - t0
        fcntl.flock(lf, fcntl.LOCK_UN)

    vd = json.loads(verdict_p.read_text()) if verdict_p.exists() else {}
    res = {
        "target": target,
        "bytes": src_path.stat().st_size,
        "sha256": sha256_file(src_path),
        "lint_rc": lp.returncode,
        "check_rc": proc.returncode,
        "wait_lock_sec": round(wait_sec, 2),
        "seconds": round(elapsed, 2),
        "peak_rss_mib": round(peak_kb / 1024.0, 1),
        "verdict": vd.get("verdict"),
        "reason": vd.get("reason"),
        "guard": guard,
    }
    if proc.returncode == 0 and vd.get("verdict") == "accepted":
        out_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_path, out_dir / f"{target}.lean")
        shutil.copy2(verdict_p, out_dir / "verdict.json")
        (out_dir / "metrics.json").write_text(json.dumps(res, indent=2) + "\n")
        (out_dir / "lint.txt").write_text(lp.stdout + lp.stderr)
    else:
        print("FAIL stdout:", out_s[-2000:])
        print("FAIL stderr:", err_s[-2000:])
        errs = [ln for ln in vd.get("log","").splitlines() if "error:" in ln or "unsolved" in ln or "⊢" in ln]
        print("FAIL errors:\n" + "\n".join(errs[:30]))
    shutil.rmtree(tmp, ignore_errors=True)
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--indices", type=int, nargs="*", default=[0])
    args = ap.parse_args()
    man = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    cases = json.loads((PKG / "cases.json").read_text())
    leaves = man["compact_leaves"]
    for idx in args.indices:
        lm = leaves[idx]
        t = lm["target"]
        p = TA / "leaves" / f"{t}.lean"
        print(f"[verify_leaf] [{idx}] {t} ({p.stat().st_size} B) ...", flush=True)
        r = verify_one(t, p, cases, leaf_meta=lm)
        print(json.dumps(r), flush=True)

if __name__ == "__main__":
    main()
