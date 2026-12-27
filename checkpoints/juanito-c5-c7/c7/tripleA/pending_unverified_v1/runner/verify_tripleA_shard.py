#!/usr/bin/env python3
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time, traceback
from pathlib import Path

PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def ancestor_reductions(target: str, v22_root: str) -> list[str]:
    parts = target.split(".")
    base_len = len((v22_root + ".H2.R1.H1").split("."))
    anc = []
    for i in range(base_len + 1, len(parts) + 1):
        if parts[i - 1] == "R1":
            anc.append(".".join(parts[:i]))
    return anc

def parse_axioms_from_log(log_text: str) -> list[str] | None:
    m = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]", log_text)
    if not m:
        return None
    inner = m.group(1).strip()
    if not inner:
        return []
    return [x.strip() for x in inner.split(",") if x.strip()]

def verify_one(target: str, leaf_meta: dict, manifest: dict, repo_root: Path, fc_dir: Path, oma_base: Path, out_root: Path, run_url: str, shard: str) -> dict:
    src_path = repo_root / "leaves" / f"{target}.lean"
    actual_sha = sha256_file(src_path)
    assert actual_sha == leaf_meta["sha256"], f"SHA mismatch for {target}: {actual_sha} != {leaf_meta['sha256']}"
    actual_bytes = src_path.stat().st_size
    assert actual_bytes <= 524288, f"Size > 524288 for {target}: {actual_bytes}"

    tmp = Path(f"/tmp/oma_tal_{hashlib.sha1(target.encode()).hexdigest()[:12]}")
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(oma_base), str(oma)])

    env = os.environ.copy()
    for kk in ["LEAN_PATH", "LEAN_SRC_PATH", "OMA_LINT_BASE_FILES", "OMA_CHECK", "OMA_CHECK_GIT_SOURCE",
               "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_PREVIEW_KEY", "MATHLIB_CACHE_GET_URL", "MATHLIB_CACHE_FROM"]:
        env.pop(kk, None)
    env.update(
        PATH=os.environ["HOME"] + "/.elan/bin:" + env["PATH"],
        LEAN_NUM_THREADS="1",
        OMA_FC=str(fc_dir),
        OMA_LINT_BASE=PIN,
        OMA_LINT_MERGED="1",
        GIT_TERMINAL_PROMPT="0",
        GIT_NO_LAZY_FETCH="1",
    )

    red_src_dir = repo_root / "reductions"
    for fname in manifest["base_reductions"]:
        dst = oma / "reductions" / fname
        if not dst.exists():
            dst.write_bytes((red_src_dir / fname).read_bytes())

    for a in ancestor_reductions(target, manifest["v22_root"]):
        src_r = red_src_dir / f"{a}.lean"
        assert src_r.exists(), f"Missing ancestor reduction {src_r}"
        (oma / "reductions" / f"{a}.lean").write_bytes(src_r.read_bytes())

    dst_rel = f"proofs/{target}.lean"
    (oma / dst_rel).parent.mkdir(parents=True, exist_ok=True)
    (oma / dst_rel).write_bytes(src_path.read_bytes())

    lp = subprocess.run([sys.executable, str(oma / "tools/lint.py"), "--code", str(oma / dst_rel)],
                        capture_output=True, text=True, cwd=str(oma))
    verdict_p = tmp / "verdict.json"

    t0 = time.time()
    proc = subprocess.run(["bash", "tools/check.sh", dst_rel, str(verdict_p)],
                          cwd=str(oma), env=env, capture_output=True, text=True)
    elapsed = time.time() - t0

    vd = json.loads(verdict_p.read_text()) if verdict_p.exists() else {}
    parsed_ax = parse_axioms_from_log(vd.get("log", ""))
    axioms_ok = (parsed_ax is not None) and set(parsed_ax).issubset(ALLOWED_AXIOMS)
    accepted = (proc.returncode == 0 and lp.returncode == 0 and vd.get("verdict") == "accepted" and axioms_ok)

    res = {
        "target": target,
        "bytes": actual_bytes,
        "sha256": actual_sha,
        "lint_rc": lp.returncode,
        "check_rc": proc.returncode,
        "seconds": round(elapsed, 2),
        "verdict": vd.get("verdict"),
        "reason": vd.get("reason"),
        "axioms": parsed_ax,
        "actions_run_url": run_url,
        "actions_shard": shard,
    }

    if accepted:
        out_dir = out_root / target
        out_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_path, out_dir / f"{target}.lean")
        shutil.copy2(verdict_p, out_dir / "verdict.json")
        (out_dir / "metrics.json").write_text(json.dumps(res, indent=2) + "\n")
        (out_dir / "lint.txt").write_text(lp.stdout + lp.stderr)
        print(f"[ACCEPTED] {target} ({actual_bytes} B, {elapsed:.1f}s, axioms={parsed_ax})", flush=True)
    else:
        fail_dir = out_root / "_failed" / target
        fail_dir.mkdir(parents=True, exist_ok=True)
        if verdict_p.exists():
            shutil.copy2(verdict_p, fail_dir / "verdict.json")
        (fail_dir / "metrics.json").write_text(json.dumps(res, indent=2) + "\n")
        (fail_dir / "lint.txt").write_text(lp.stdout + lp.stderr)
        (fail_dir / "stdout_stderr.txt").write_text(proc.stdout[-4000:] + "\n---STDERR---\n" + proc.stderr[-4000:])
        print(f"[FAILED] {target} rc={proc.returncode} lint_rc={lp.returncode} verdict={vd.get('verdict')} reason={vd.get('reason')} ({elapsed:.1f}s)", flush=True)

    shutil.rmtree(tmp, ignore_errors=True)
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", required=True)
    ap.add_argument("--fc", required=True)
    ap.add_argument("--oma", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    repo_root = Path.cwd()
    fc_dir = Path(args.fc)
    oma_base = Path(args.oma)
    out_root = Path(args.out)
    out_root.mkdir(parents=True, exist_ok=True)

    run_url = ""
    if os.environ.get("GITHUB_SERVER_URL") and os.environ.get("GITHUB_REPOSITORY") and os.environ.get("GITHUB_RUN_ID"):
        run_url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}"

    manifest = json.loads((repo_root / "manifest.json").read_text())
    if args.shard == "pilot":
        keys = manifest["pilot"]
    else:
        keys = manifest["shards"][args.shard]

    t0 = time.time()
    accepted = []
    failed = []
    for i, k in enumerate(keys, 1):
        try:
            res = verify_one(k, manifest["leaves"][k], manifest, repo_root, fc_dir, oma_base, out_root, run_url, args.shard)
            if res.get("verdict") == "accepted" and res.get("check_rc") == 0 and res.get("lint_rc") == 0:
                accepted.append(k)
            else:
                failed.append({"target": k, "verdict": res.get("verdict"), "reason": res.get("reason"), "check_rc": res.get("check_rc")})
        except Exception as e:
            failed.append({"target": k, "error": f"{type(e).__name__}: {e}"})
            print(f"[ERROR {k}] {type(e).__name__}: {e}", flush=True)
            traceback.print_exc()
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
