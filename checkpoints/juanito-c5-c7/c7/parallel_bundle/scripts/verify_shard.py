#!/usr/bin/env python3
import argparse, hashlib, json, os, shutil, subprocess, sys, threading, time, traceback
from pathlib import Path

PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
CHECK_SH_SHA = "94de7ad03c0ac93716a859b4053379bd899a6c380af38ecccdfb4434e1b2df8d"
LINT_PY_SHA = "70e3658c0e428ed840c2f5e7a595307d78a85611e0a955880504933cd3c2bc22"
MAX_BYTES = 524288

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def measured(args, cwd, env, log):
    t0 = time.time()
    peak = [0]
    with open(log, "w") as f:
        p = subprocess.Popen(args, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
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
                            except Exception:
                                pass
                    children = {}
                    for pid, (ppid, rss) in procs.items():
                        children.setdefault(ppid, []).append(pid)
                    stack = [p.pid]
                    total = 0
                    while stack:
                        cur = stack.pop()
                        if cur in procs:
                            total += procs[cur][1]
                        stack.extend(children.get(cur, []))
                    if total > peak[0]:
                        peak[0] = total
                except Exception:
                    pass
                stop.wait(0.25)
        th = threading.Thread(target=sample, daemon=True)
        th.start()
        _, st, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(st)
        stop.set()
        th.join()
    return dict(
        exit=p.returncode,
        seconds=round(time.time() - t0, 2),
        peak_tree_rss_mib=round(peak[0] / 1048576, 1),
        max_process_rss_mib=round(ru.ru_maxrss / 1024, 1),
    )

def verify_one(key: str, spec: dict, repo_root: Path, fc_dir: Path, oma_base: Path, out_root: Path, run_url: str, shard_name: str):
    rel_file = spec["file"]
    target = spec["target"]
    p_name, j_idx = target.rsplit(".H", 1)
    cand_path = repo_root / "candidates" / spec["cand_name"]
    assert cand_path.exists(), f"Missing candidate {cand_path}"
    cand_bytes = cand_path.stat().st_size
    assert cand_bytes <= MAX_BYTES, f"Candidate {key} exceeds {MAX_BYTES} B: {cand_bytes}"

    env = os.environ.copy()
    for k in [
        "LEAN_PATH", "LEAN_SRC_PATH", "OMA_LINT_BASE_FILES", "OMA_CHECK", "OMA_CHECK_GIT_SOURCE",
        "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_PREVIEW_KEY", "MATHLIB_CACHE_GET_URL", "MATHLIB_CACHE_FROM",
    ]:
        env.pop(k, None)
    env.update(
        PATH=os.environ["HOME"] + "/.elan/bin:" + env["PATH"],
        LEAN_NUM_THREADS="1",
        OMA_FC=str(fc_dir),
        OMA_LINT_BASE=PIN,
        OMA_LINT_MERGED="1",
        GIT_TERMINAL_PROMPT="0",
        GIT_NO_LAZY_FETCH="1",
    )

    tmp = Path(f"/tmp/oma_verify_{key}")
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    tests = tmp / "tests"
    tests.mkdir()
    subprocess.check_call(["cp", "-a", str(oma_base), str(oma)])

    def run(args, cwd=oma):
        return subprocess.check_output(args, cwd=cwd, env=env, text=True)

    assert run(["git", "rev-parse", "HEAD"]).strip() == PIN
    assert not run(["git", "status", "--porcelain"]).strip()

    oma_obj_lines = (repo_root / "oma-objects.txt").read_text().splitlines()
    checker_manifest = []
    pinned_files = set()
    for line in oma_obj_lines:
        blob, h_pin, f_pin = line.split()
        actual_h = sha(oma / f_pin)
        assert actual_h == h_pin, f"SHA mismatch for {f_pin}: {actual_h} != {h_pin}"
        assert run(["git", "rev-parse", PIN + ":" + f_pin]).strip() == blob, f"Blob mismatch for {f_pin}"
        if f_pin == "tools/check.sh":
            assert actual_h == CHECK_SH_SHA
        if f_pin == "tools/lint.py":
            assert actual_h == LINT_PY_SHA
        checker_manifest.append(f"{h_pin}  {f_pin}")
        pinned_files.add(f_pin)

    # Stage proposed ancestors cleanly with Lean 4.33.1 simp normalization
    for rel in spec["inputs"]:
        src = repo_root / "inputs" / rel
        dst = oma / "reductions" / src.name
        raw = src.read_text()
        if f"reductions/{src.name}" not in pinned_files and ".2.val=0" in raw and "(by simp [e1])" in raw:
            raw = raw.replace("(by simp [e0])", "(by simp only [e0, iff_true, iff_false])").replace(
                "(by simp [e1])", "(by simp only [e1, iff_true, iff_false])"
            )
            dst.write_text(raw)
        else:
            dst.write_bytes(src.read_bytes())

    # Lineage check
    look = run(["python3", "-I", "tools/lint.py", "--base-paths", rel_file]).splitlines()
    assert rel_file in look and f"proofs/{target}.lean" in look
    present = run(["git", "--literal-pathspecs", "ls-tree", "--name-only", PIN, "--", *look])
    assert not present.strip(), f"Conflict: {present}"
    h = sha(cand_path)
    (tests / "lineage.json").write_text(json.dumps(dict(rev=PIN, sha256=h, queried=look, present=[]), indent=2) + "\n")

    # Place candidate proof
    (oma / rel_file).parent.mkdir(exist_ok=True)
    (oma / rel_file).write_bytes(cand_path.read_bytes())

    out_dir = out_root / "cases" / key
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True)
    (out_dir / "checker.sha256").write_text("\n".join(checker_manifest) + "\n")
    shutil.copy2(cand_path, out_dir / Path(rel_file).name)
    shutil.copy2(tests / "lineage.json", out_dir / "lineage.json")

    # Official batch-lint-only
    lint_json = tests / "lint.json"
    lint = measured(["bash", "tools/check.sh", rel_file, str(lint_json), "--batch-lint-only"], oma, env, out_dir / "lint.log")
    metrics = dict(
        key=key,
        rel_file=rel_file,
        sha256=h,
        bytes=cand_bytes,
        oma_commit=PIN,
        lint=lint,
        verified_on="github-actions",
        shard=shard_name,
        run_url=run_url,
    )
    if lint["exit"] == 0:
        shutil.copy2(lint_json, out_dir / "lint.json")
        data = json.loads(lint_json.read_text())
        assert data["ok"] and data["file"] == rel_file and data["type"] == "step"
        assert data["target"] == "OMA.R_" + p_name.replace(".", "_") + ".H" + j_idx
        assert data["theorem"] == "OMA.solution" and data["polarity"] == "proof"

        # Stage & check merged ancestry
        imp_d = tests / "imports"
        for nm in ["OMAReductions", "OMAStatements"]:
            (imp_d / nm).mkdir(parents=True)
        run(["lean", "--run", str(oma / "tools/oma_stage.lean"), str(oma), data["imports"]], cwd=imp_d)
        anc = run(["python3", "-I", str(oma / "tools/lint.py"), "--merged", str(imp_d), data["imports"]])
        (out_dir / "ancestors.json").write_text(anc)
        assert json.loads(anc)["ok"]

        ident = Path(rel_file).stem
        check = measured(["bash", "tools/oma.sh", "check", ident], oma, env, out_dir / "check.log")
        metrics["check"] = check
        if (oma / ".oma/verdict.json").exists():
            shutil.copy2(oma / ".oma/verdict.json", out_dir / "verdict.json")
            v = json.loads((out_dir / "verdict.json").read_text())
            metrics["verdict"] = v.get("verdict")
            metrics["reason"] = v.get("reason")
            metrics["axioms"] = v.get("axioms")

    (out_dir / "metrics.json").write_text(json.dumps(metrics, indent=2) + "\n")
    shutil.rmtree(tmp, ignore_errors=True)
    print(
        f"[{key}] bytes={metrics['bytes']} lint={lint['exit']} check={metrics.get('check',{}).get('exit')} "
        f"sec={metrics.get('check',{}).get('seconds')} rss={metrics.get('check',{}).get('peak_tree_rss_mib')} MiB "
        f"verdict={metrics.get('verdict')} :: {metrics.get('reason')}",
        flush=True,
    )
    return metrics

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", required=True)
    ap.add_argument("--fc", required=True)
    ap.add_argument("--oma", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    fc_dir = Path(args.fc).resolve()
    oma_base = Path(args.oma).resolve()
    out_root = Path(args.out).resolve()
    out_root.mkdir(parents=True, exist_ok=True)

    run_url = ""
    if os.environ.get("GITHUB_SERVER_URL") and os.environ.get("GITHUB_REPOSITORY") and os.environ.get("GITHUB_RUN_ID"):
        run_url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}"

    cases = json.loads((repo_root / "cases_ci.json").read_text())
    shards_data = json.loads((repo_root / "shards.json").read_text())
    if args.shard == "pilot":
        keys = shards_data["pilot"]
    else:
        keys = shards_data["shards"][args.shard]

    t0 = time.time()
    accepted = []
    failed = []
    for i, k in enumerate(keys, 1):
        try:
            res = verify_one(k, cases[k], repo_root, fc_dir, oma_base, out_root, run_url, args.shard)
            if res.get("verdict") == "accepted":
                accepted.append(k)
            else:
                failed.append({"key": k, "error": f"verdict={res.get('verdict')} reason={res.get('reason')}"})
        except Exception as e:
            failed.append({"key": k, "error": f"{type(e).__name__}: {e}"})
            print(f"[ERROR {k}] {type(e).__name__}: {e}", flush=True)
            traceback.print_exc()
        if i % 10 == 0 or i == len(keys):
            print(f"=== Progress {args.shard}: {i}/{len(keys)} | accepted={len(accepted)} failed={len(failed)} elapsed={time.time()-t0:.1f}s ===", flush=True)

    summary = {
        "shard": args.shard,
        "run_url": run_url,
        "total": len(keys),
        "accepted_count": len(accepted),
        "failed_count": len(failed),
        "elapsed_sec": round(time.time() - t0, 1),
        "accepted": accepted,
        "failed": failed,
    }
    (out_root / "shard_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "accepted"}, indent=2), flush=True)
    if failed:
        sys.exit(1)

if __name__ == "__main__":
    main()
