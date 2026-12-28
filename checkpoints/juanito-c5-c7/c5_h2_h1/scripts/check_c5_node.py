#!/usr/bin/env python3
"""Official pinned 26b4f6bc checker runner for C5.H2.H1 nodes (1 Lean at a time, LEAN_NUM_THREADS=1)."""
import argparse, fcntl, hashlib, json, os, shutil, subprocess, sys, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
G2 = Path("/workspace/snake-in-the-box-q7/git_delivery_branch/checkpoints/h2-6687/r2/reductions")
COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
LOCK_FILE = "/tmp/q7_lean_slot.lock"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BASE_ANCESTORS = [
    G2 / "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.lean",
    G2 / "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.lean",
    PKG / "parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean",
    PKG / "parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean",
]

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def extract_axioms(vd: dict, log_text: str) -> list[str]:
    if isinstance(vd.get("axioms"), list) and vd["axioms"]:
        return vd["axioms"]
    combined = (vd.get("log") or "") + "\n" + log_text
    marker = "depends on axioms:"
    idx = combined.rfind(marker)
    if idx != -1:
        rest = combined[idx + len(marker):]
        lb = rest.find("[")
        rb = rest.find("]", lb + 1) if lb != -1 else -1
        if lb != -1 and rb != -1:
            return [x.strip() for x in rest[lb + 1:rb].split(",") if x.strip()]
    return []

def ancestor_c5_reds(target: str, is_reduction: bool) -> list[str]:
    base_prefix = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1"
    parts = target.split(".")
    base_len = len(base_prefix.split("."))
    end_i = len(parts) if is_reduction else len(parts) + 1
    return [".".join(parts[:i]) for i in range(base_len + 1, end_i) if parts[i - 1] == "R1"]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--kind", choices=["reduction", "proof"], required=True)
    ap.add_argument("--target", required=True)
    ap.add_argument("--src", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--extra-red-dir", type=Path, action="append", default=[])
    ap.add_argument("--steps", type=int, default=0)
    ap.add_argument("--lint-only", action="store_true")
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if not args.lint_only and (args.out_dir / "metrics.json").exists():
        m = json.loads((args.out_dir / "metrics.json").read_text())
        if m.get("verdict") == "accepted":
            print(f"[{args.tag}] ALREADY ACCEPTED — skipping rerun", flush=True)
            return

    tmp = Path(f"/tmp/oma_c5_{args.tag}")
    if tmp.exists(): shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(O), str(oma)])

    pin_actual = subprocess.check_output(["git", "-C", str(oma), "rev-parse", "HEAD"], text=True).strip()
    assert pin_actual == PIN, f"checker pin mismatch: {pin_actual}"

    for a in BASE_ANCESTORS:
        d = oma / "reductions" / a.name
        if not d.exists():
            d.write_bytes(a.read_bytes())

    red_dirs = [COL / "reductions"] + args.extra_red_dir
    for anc in ancestor_c5_reds(args.target, is_reduction=(args.kind == "reduction")):
        found = None
        for rd in red_dirs:
            cand = rd / f"{anc}.lean"
            if cand.exists():
                found = cand; break
        assert found is not None, f"Missing ancestor reduction {anc}.lean in {red_dirs}"
        (oma / "reductions" / f"{anc}.lean").write_bytes(found.read_bytes())

    dst_rel = f"reductions/{args.target}.lean" if args.kind == "reduction" else f"proofs/{args.target}.lean"
    (oma / dst_rel).parent.mkdir(parents=True, exist_ok=True)
    (oma / dst_rel).write_bytes(args.src.read_bytes())

    env = os.environ.copy()
    for kk in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
               "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(kk, None)
    env.update(
        PATH=os.environ["HOME"] + "/.elan/bin:" + env["PATH"],
        LEAN_NUM_THREADS="1",
        OMA_FC=str(FC),
        OMA_LINT_BASE=PIN,
        OMA_LINT_MERGED="1",
        GIT_TERMINAL_PROMPT="0",
        GIT_NO_LAZY_FETCH="1",
    )

    lint_json = tmp / "lint.json"
    p_lint = subprocess.run(["bash", "tools/check.sh", dst_rel, str(lint_json), "--batch-lint-only"],
                            cwd=str(oma), env=env, capture_output=True, text=True)
    if lint_json.exists(): shutil.copy2(lint_json, args.out_dir / "lint.json")
    (args.out_dir / "lint.log").write_text(p_lint.stdout + p_lint.stderr)
    if p_lint.returncode != 0:
        print(f"[{args.tag}] LINT FAILED rc={p_lint.returncode}: {(args.out_dir / "lint.json").read_text() if (args.out_dir / "lint.json").exists() else p_lint.stderr}", flush=True)
        sys.exit(2)
    if args.lint_only:
        print(f"[{args.tag}] LINT OK ({args.src.stat().st_size} B)", flush=True)
        shutil.rmtree(tmp, ignore_errors=True)
        return

    verdict_json = tmp / "verdict.json"
    check_log = tmp / "check.log"
    peak = [0]
    t_wait0 = time.time()
    with open(LOCK_FILE, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        wait_sec = round(time.time() - t_wait0, 2)
        t0 = time.time()
        print(f"[{args.tag}] START official check.sh {dst_rel} ({args.src.stat().st_size} B, steps={args.steps})", flush=True)
        with open(check_log, "w") as f:
            p = subprocess.Popen(["bash", "tools/check.sh", dst_rel, str(verdict_json)],
                                 cwd=str(oma), env=env, stdout=f, stderr=subprocess.STDOUT)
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
            stop.set(); th.join(timeout=2.0)
        elapsed = round(time.time() - t0, 2)

    shutil.copy2(check_log, args.out_dir / "check.log")
    vd = {}
    if verdict_json.exists():
        shutil.copy2(verdict_json, args.out_dir / "verdict.json")
        vd = json.loads(verdict_json.read_text())
    log_text = check_log.read_text()
    axioms = extract_axioms(vd, log_text)
    axioms_ok = bool(axioms) and set(axioms).issubset(ALLOWED_AXIOMS)
    metrics = {
        "tag": args.tag, "kind": args.kind, "target": args.target,
        "checker_pin": PIN, "bytes": args.src.stat().st_size,
        "sha256": sha256_file(args.src), "live_steps": args.steps,
        "lint_rc": 0, "check_rc": rc, "wait_lock_sec": wait_sec,
        "elapsed_sec": elapsed, "peak_tree_rss_mib": round(peak[0] / (1024*1024), 1),
        "verdict": vd.get("verdict", "error"), "reason": vd.get("reason", ""),
        "axioms": axioms, "axioms_ok": axioms_ok,
    }
    (args.out_dir / "metrics.json").write_text(json.dumps(metrics, indent=2) + "\n")
    print(f"[{args.tag}] DONE verdict={metrics["verdict"]} rc={rc} elapsed={elapsed}s peak_rss={metrics["peak_tree_rss_mib"]}MiB axioms={axioms}", flush=True)
    if metrics["verdict"] != "accepted":
        print("TAIL LOG:", log_text[-1200:], flush=True)
    shutil.rmtree(tmp, ignore_errors=True)
    if metrics["verdict"] != "accepted" or not axioms_ok:
        sys.exit(1)

if __name__ == "__main__":
    main()
