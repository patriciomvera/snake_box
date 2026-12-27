#!/usr/bin/env python3
"""
Verify TripleA reductions (under v22_R1_H2_R1.H1) using UNCHANGED official checker 26b4f6bc.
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
OUT = TA / "verified"
LOCK_FILE = "/tmp/q7_lean_slot.lock"

V22_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"
V22_BASE_REDS = [
    f"reductions/{V22_ROOT}.lean",
    f"reductions/{V22_ROOT}.H2.R1.lean",
]

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def ancestor_targets(target: str) -> list[str]:
    # e.g. ...H1.R1.H2.R1 -> [...H1.R1]
    parts = target.split(".")
    base_len = len((V22_ROOT + ".H2.R1.H1").split("."))
    anc = []
    # Every ".R1" after base_len except the final target itself
    for i in range(base_len + 1, len(parts)):
        if parts[i - 1] == "R1":
            anc.append(".".join(parts[:i]))
    return anc

def verify_one(target: str, src_path: Path, cases: dict) -> dict:
    out_dir = OUT / target
    if (out_dir / "verdict.json").exists():
        vd = json.loads((out_dir / "verdict.json").read_text())
        if vd.get("verdict") == "accepted":
            return {"target": target, "skipped": True, "verdict": "accepted"}

    tmp = Path(f"/tmp/oma_ta_{hashlib.sha1(target.encode()).hexdigest()[:12]}")
    if tmp.exists(): shutil.rmtree(tmp)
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

    # Stage accepted v22 base reductions (v22_R1, v22_R1_H2_R1)
    for prel in V22_BASE_REDS:
        src = V22_GATES / prel
        dst = oma / prel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())

    # Stage ancestor TripleA reductions
    for anc in ancestor_targets(target):
        src = TA / "reductions" / f"{anc}.lean"
        dst = oma / "reductions" / f"{anc}.lean"
        dst.write_bytes(src.read_bytes())

    rel_file = f"reductions/{target}.lean"
    dst_cand = oma / rel_file
    dst_cand.parent.mkdir(parents=True, exist_ok=True)
    dst_cand.write_bytes(src_path.read_bytes())

    lint_json = tmp / "lint.json"
    p_lint = subprocess.run(["bash", "tools/check.sh", rel_file, str(lint_json), "--batch-lint-only"],
                            cwd=oma, env=env, capture_output=True, text=True)
    if p_lint.returncode != 0:
        shutil.rmtree(tmp, ignore_errors=True)
        return {"target": target, "lint_rc": p_lint.returncode, "stderr": p_lint.stderr[:300]}

    verdict_json = tmp / "verdict.json"
    check_log = tmp / "check.log"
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
            _, st, _ = os.wait4(p.pid, 0)
            rc = os.waitstatus_to_exitcode(st)
            stop.set(); th.join()
        sec = round(time.time() - t0, 2)
        fcntl.flock(lf, fcntl.LOCK_UN)

    verdict = json.loads(verdict_json.read_text()) if verdict_json.exists() else {}
    res = {
        "target": target, "bytes": src_path.stat().st_size, "sha256": sha256_file(src_path),
        "lint_rc": 0, "check_rc": rc, "wait_lock_sec": wait_sec, "seconds": sec,
        "peak_tree_rss_mib": round(peak[0]/1048576, 1),
        "verdict": verdict.get("verdict"), "reason": verdict.get("reason"),
    }
    if rc == 0 and verdict.get("verdict") == "accepted":
        out_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_path, out_dir / f"{target}.lean")
        shutil.copy2(lint_json, out_dir / "lint.json")
        shutil.copy2(verdict_json, out_dir / "verdict.json")
        (out_dir / "metrics.json").write_text(json.dumps(res, indent=2) + "\n")
    else:
        res["log_tail"] = (verdict.get("log") or "")[-600:]
    shutil.rmtree(tmp, ignore_errors=True)
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=5)
    args = ap.parse_args()
    cases = json.loads((PKG / "cases.json").read_text())
    m = json.loads((TA / "tripleA_compact_manifest.json").read_text())
    # Sort shallowest first so parent reductions are verified before children
    reds = sorted(m["reductions"], key=lambda r: (len(r["target"].split(".")), r["target"]))[:args.limit]
    ok, fail = 0, 0
    for idx, r in enumerate(reds, 1):
        res = verify_one(r["target"], Path(r["file"]), cases)
        print(f"[{idx}/{len(reds)}] {res}", flush=True)
        if res.get("verdict") == "accepted": ok += 1
        else: fail += 1
    print(f"DONE: ok={ok}, fail={fail}", flush=True)
    sys.exit(0 if fail == 0 else 1)

if __name__ == "__main__":
    main()
