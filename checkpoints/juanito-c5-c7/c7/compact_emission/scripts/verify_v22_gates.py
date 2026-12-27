#!/usr/bin/env python3
"""
Lint and officially verify the 5 vseven_delivery22 root reductions & proof gates
using UNCHANGED official checker 26b4f6bc54ca49aa93a9f51111849daac01d9519.
Every Lean invocation runs under flock /tmp/q7_lean_slot.lock (released between files).
"""
import argparse, fcntl, hashlib, json, os, shutil, subprocess, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
GATES = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/v22_gates")
OUT = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/v22_verified")
LOCK_FILE = "/tmp/q7_lean_slot.lock"

ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"

# Ancestor reductions already accepted in PKG/branch up to vseven_delivery2
# Find them from cases.json for vseven_delivery2!
ORDERED_TARGETS = [
    ("v22_R1",          f"reductions/{ROOT}.lean"),
    ("v22_R1_H3",       f"proofs/{ROOT}.H3.lean"),
    ("v22_R1_H1_R1",    f"reductions/{ROOT}.H1.R1.lean"),
    ("v22_R1_H1_R1_H1", f"proofs/{ROOT}.H1.R1.H1.lean"),
    ("v22_R1_H2_R1",    f"reductions/{ROOT}.H2.R1.lean"),
]

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def stage_oma(tmp: Path, rel_file: str, prior_rels: list[str], cases: dict) -> tuple[Path, dict]:
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(O), str(oma)])
    env = os.environ.copy()
    for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
              "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(k, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, OMA_LINT_MERGED="1", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    # Stage accepted ancestors of vseven_delivery2 (including vseven_delivery2 itself)
    v2 = cases["vseven_delivery2"]
    pinned_files = {line.split()[2] for line in (PKG / "oma-objects.txt").read_text().splitlines()}
    for rel in list(v2["inputs"]) + [v2["file"]]:
        src = PKG / rel
        dst = oma / "reductions" / src.name
        if not dst.exists():
            dst.write_bytes(src.read_bytes())

    # Stage our newly generated parent reductions needed by this target
    for prel in prior_rels:
        if prel.startswith("reductions/"):
            src = GATES / prel
            dst = oma / prel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(src.read_bytes())

    # Place target file
    src = GATES / rel_file
    dst = oma / rel_file
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(src.read_bytes())
    return oma, env

def run_check_locked(oma: Path, env: dict, rel_file: str, verdict_json: Path, check_log: Path) -> dict:
    t_wait0 = time.time()
    with open(LOCK_FILE, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        wait_sec = round(time.time() - t_wait0, 2)
        t0 = time.time()
        peak = [0]
        with open(check_log, "w") as f:
            p = subprocess.Popen(["bash", "tools/check.sh", rel_file, str(verdict_json)],
                                 cwd=oma, env=env, stdout=f, stderr=subprocess.STDOUT)
            stop = threading.Event()
            def sample():
                while not stop.is_set():
                    try:
                        procs = {}
                        for d in os.listdir("/proc"):
                            if d.isdigit():
                                try:
                                    s = Path("/proc", d, "stat").read_text()
                                    rest = s[s.rfind(")")+2:].split()
                                    procs[int(d)] = (int(rest[1]), int(rest[21]) * 4096)
                                except Exception: pass
                        children = {}
                        for pid, (ppid, rss) in procs.items():
                            children.setdefault(ppid, []).append(pid)
                        stack = [p.pid]; total = 0
                        while stack:
                            cur = stack.pop()
                            if cur in procs: total += procs[cur][1]
                            stack.extend(children.get(cur, []))
                        if total > peak[0]: peak[0] = total
                    except Exception: pass
                    stop.wait(0.25)
            th = threading.Thread(target=sample, daemon=True); th.start()
            _, st, ru = os.wait4(p.pid, 0)
            rc = os.waitstatus_to_exitcode(st)
            stop.set(); th.join()
        sec = round(time.time() - t0, 2)
        fcntl.flock(lf, fcntl.LOCK_UN)
    return {"rc": rc, "wait_lock_sec": wait_sec, "seconds": sec, "peak_tree_rss_mib": round(peak[0]/1048576, 1)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lint-only", action="store_true")
    ap.add_argument("--only", default="", help="comma-separated keys to run")
    args = ap.parse_args()

    cases = json.loads((PKG / "cases.json").read_text())
    OUT.mkdir(parents=True, exist_ok=True)
    only_set = set(args.only.split(",")) if args.only else None

    prior_rels = []
    summary = []
    for key, rel_file in ORDERED_TARGETS:
        if only_set and key not in only_set:
            prior_rels.append(rel_file)
            continue
        tmp = Path(f"/tmp/oma_v22_{key}")
        if tmp.exists(): shutil.rmtree(tmp)
        tmp.mkdir(parents=True)
        oma, env = stage_oma(tmp, rel_file, prior_rels, cases)

        lint_json = tmp / "lint.json"
        p_lint = subprocess.run(["bash", "tools/check.sh", rel_file, str(lint_json), "--batch-lint-only"],
                                cwd=oma, env=env, capture_output=True, text=True)
        lint_data = json.loads(lint_json.read_text()) if lint_json.exists() else {}
        src_path = GATES / rel_file
        rec = {
            "key": key, "file": rel_file, "bytes": src_path.stat().st_size,
            "sha256": sha(src_path), "lint_rc": p_lint.returncode,
            "lint_ok": lint_data.get("ok"), "lint_errors": lint_data.get("errors"),
        }
        if not args.lint_only and p_lint.returncode == 0:
            vdir = OUT / key
            vdir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src_path, vdir / src_path.name)
            shutil.copy2(lint_json, vdir / "lint.json")
            verdict_json = vdir / "verdict.json"
            check_log = vdir / "check.log"
            m = run_check_locked(oma, env, rel_file, verdict_json, check_log)
            rec.update(m)
            if verdict_json.exists():
                v = json.loads(verdict_json.read_text())
                rec["verdict"] = v.get("verdict")
                rec["reason"] = v.get("reason")
            (vdir / "metrics.json").write_text(json.dumps(rec, indent=2) + "\n")
        print(json.dumps(rec), flush=True)
        summary.append(rec)
        shutil.rmtree(tmp, ignore_errors=True)
        prior_rels.append(rel_file)

    (OUT / ("lint_summary.json" if args.lint_only else "verify_summary.json")).write_text(json.dumps(summary, indent=2) + "\n")

if __name__ == "__main__":
    main()
