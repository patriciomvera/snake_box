#!/usr/bin/env python3
"""
Verify pending compact214 roots from compact214_manifest_v2.json
using emit_compact_214.verify_compact_root (unchanged checker 26b4f6bc,
flock /tmp/q7_lean_slot.lock per file, cleans /tmp/oma_compact_<key>).
"""
import argparse, hashlib, json, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
MANIFEST_PATH = WORK / "wt_compact/checkpoints/juanito-c5-c7/c7/compact214/compact214_manifest_v2.json"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
GEN_DIR = WORK / "compact_214_generated"
ACC_DIR = WORK / "compact_214_accepted"
LOG_JSONL = WORK / "compact_214_verify_log.jsonl"

sys.path.insert(0, str(WORK))
import emit_compact_214 as ec
import verify_tripleA_leaf as vtl

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def already_accepted(key: str) -> bool:
    vp = ACC_DIR / key / "verdict.json"
    if not vp.exists():
        return False
    try:
        return json.loads(vp.read_text()).get("verdict") == "accepted"
    except Exception:
        return False

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--prefix", default="vseven_delivery2142", help="Root ID prefix to filter")
    ap.add_argument("--exclude-prefix", default="vseven_delivery214341", help="Exclude prefix")
    ap.add_argument("--limit", type=int, default=12, help="Max roots to verify in this batch")
    ap.add_argument("--sort-by-steps", action="store_true", help="Smallest live_steps first")
    ap.add_argument("keys", nargs="*", help="Explicit root keys (overrides prefix/limit)")
    args = ap.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text())
    by_id = {r["id"]: r for r in manifest["compact_roots"]}
    cases = json.loads((PKG / "cases.json").read_text())

    if args.keys:
        todo = [by_id[k] for k in args.keys if k in by_id]
    else:
        todo = [
            r for r in manifest["compact_roots"]
            if r["id"].startswith(args.prefix)
            and (not args.exclude_prefix or not r["id"].startswith(args.exclude_prefix))
            and not already_accepted(r["id"])
        ]
        if args.sort_by_steps:
            todo.sort(key=lambda r: (r["live_steps"], r["bytes"], r["id"]))
        todo = todo[:args.limit]

    print(f"[batch] starting {len(todo)} compact roots (prefix={args.prefix})", flush=True)
    ok_cnt, fail_cnt = 0, 0
    for idx, r in enumerate(todo, 1):
        k = r["id"]
        if already_accepted(k):
            print(f"[{idx}/{len(todo)}] SKIP already accepted: {k}", flush=True)
            continue
        gen_p = GEN_DIR / f"{k}.lean"
        if not gen_p.exists():
            print(f"[{idx}/{len(todo)}] ERROR missing generated file: {gen_p}", flush=True)
            fail_cnt += 1
            continue
        h = sha256_file(gen_p)
        b = gen_p.stat().st_size
        print(f"[{idx}/{len(todo)}] VERIFYING {k} (steps={r['live_steps']}, leaves={r['leaves_covered_count']}, bytes={b}) ...", flush=True)
        if b > 524288:
            print(f"[{idx}/{len(todo)}] ABORT bytes_guard {k}: {b} > 524288", flush=True)
            fail_cnt += 1
            continue
        if r["live_steps"] > 85174:
            print(f"[{idx}/{len(todo)}] ABORT steps_guard {k}: {r['live_steps']} > 85174", flush=True)
            fail_cnt += 1
            continue
        pg = vtl.check_packed_groups_in_source(gen_p.read_text())
        if not pg["ok"]:
            print(f"[{idx}/{len(todo)}] ABORT packing_guard {k}: {pg}", flush=True)
            fail_cnt += 1
            continue
        mem_est_gib = round(2.5 + (r["live_steps"] / 85174.0) * 8.5, 2)
        guards = {
            "bytes": b,
            "bytes_limit": 524288,
            "bytes_target": 500000,
            "bytes_ok": b <= 524288,
            "live_steps": r["live_steps"],
            "live_steps_limit": 85174,
            "live_steps_ok": r["live_steps"] <= 85174,
            "memory_estimate_gib": mem_est_gib,
            "memory_limit_gib": 11.3,
            "memory_ok": mem_est_gib <= 11.3,
            "packing_guard": pg,
        }
        if not guards["memory_ok"]:
            print(f"[{idx}/{len(todo)}] ABORT memory_guard {k}: {mem_est_gib} > 11.3", flush=True)
            fail_cnt += 1
            continue
        res = ec.verify_compact_root(k, gen_p, cases)
        res["packing_guard"] = pg
        res["pre_dispatch_guards"] = guards
        mp = ACC_DIR / k / "metrics.json"
        if mp.exists():
            md = json.loads(mp.read_text())
            md["live_steps"] = r["live_steps"]
            md["bytes"] = b
            md["source_sha256"] = h
            md["packing_guard"] = pg
            md["pre_dispatch_guards"] = guards
            mp.write_text(json.dumps(md, indent=2) + "\n")
        res["ts_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        res["source_sha256"] = h
        res["bytes"] = b
        res["precheck_source_sha256"] = r.get("precheck_source_sha256", r["source_sha256"])
        res["precheck_bytes"] = r.get("precheck_bytes", r["bytes"])
        res["leaves_covered_count"] = r["leaves_covered_count"]
        res["eliminated_reductions_count"] = r["eliminated_reductions_count"]
        with LOG_JSONL.open("a") as lf:
            lf.write(json.dumps(res) + "\n")
        if res.get("check_rc") == 0 and res.get("verdict") == "accepted":
            ok_cnt += 1
            print(f"[{idx}/{len(todo)}] ACCEPTED {k}: {res['seconds']}s (wait {res['wait_lock_sec']}s), RSS {res['peak_tree_rss_mib']} MiB", flush=True)
        else:
            fail_cnt += 1
            print(f"[{idx}/{len(todo)}] FAILED {k}: {json.dumps(res)}", flush=True)
    print(f"[batch] DONE: accepted={ok_cnt}, failed={fail_cnt}", flush=True)
    sys.exit(0 if fail_cnt == 0 else 1)

if __name__ == "__main__":
    main()
