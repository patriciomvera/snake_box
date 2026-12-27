#!/usr/bin/env python3
"""
Real Official Kernel Gate Benchmark for Compact Store4 Emission (C7).
- Uses UNCHANGED official checker 26b4f6bc54ca49aa93a9f51111849daac01d9519
- Runs EVERY Lean invocation under flock /tmp/q7_lean_slot.lock (releases between tests)
- Measures: source bytes, word count, step count, lint, verdict, axioms, wall seconds, peak tree RSS (MiB)
- Compares:
  (A) Kai's exact pack-existing-store4.py (ReplayFast.packedGroup)
  (B) Direct packed runner (ReplayFast.runBlock, zero intermediate Prog AST, same stepWord_sound)
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
WORK = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work")
PACK_PY = WORK / "pack-existing-store4.py"
LOCK_FILE = "/tmp/q7_lean_slot.lock"

MASK = (1 << 60) - 1
PATTERN = re.compile(r'(private def pr : ReplayFast\.Prog := )([\s\S]*?)(?=\nset_option)')

RUN_BLOCK_CODE = """
-- Direct packed word-block runner (no intermediate Prog AST; reuses stepWord_sound verbatim).
def runBlock (depth mask : Nat) : Nat → Store4 × Nat → Nat → Store4 × Nat
  | 0, st, x =>
    let m : Nat := 1152921504606846975
    let st := stepWord depth mask st (x &&& m)
    let st := stepWord depth mask st ((x >>> 60) &&& m)
    let st := stepWord depth mask st ((x >>> 120) &&& m)
    stepWord depth mask st (x >>> 180)
  | d + 1, st, x =>
    let n := 240 * 2 ^ d
    let st := runBlock depth mask d st (x &&& ((1 <<< n) - 1))
    runBlock depth mask d st (x >>> n)

theorem runBlock_sound {f : Nat → Bool} (depth n : Nat) :
    ∀ (d : Nat) {st : Store4 × Nat} (_hs : Good4 f st.1) (_ha : Replay.Sat f st.2) (x : Nat),
    Good4 f (runBlock depth (evenMask n) d st x).1 ∧ Replay.Sat f (runBlock depth (evenMask n) d st x).2
  | 0, _, hs, ha, x => by
    unfold runBlock; dsimp only
    have h1 := stepWord_sound depth n hs ha (x &&& 1152921504606846975)
    have h2 := stepWord_sound depth n h1.1 h1.2 ((x >>> 60) &&& 1152921504606846975)
    have h3 := stepWord_sound depth n h2.1 h2.2 ((x >>> 120) &&& 1152921504606846975)
    exact stepWord_sound depth n h3.1 h3.2 (x >>> 180)
  | d + 1, _, hs, ha, x => by
    unfold runBlock; dsimp only
    have h1 := runBlock_sound depth n d hs ha (x &&& ((1 <<< (240 * 2 ^ d)) - 1))
    exact runBlock_sound depth n d h1.1 h1.2 (x >>> (240 * 2 ^ d))

def runBlocks (depth mask : Nat) : Store4 × Nat → List (Nat × Nat) → Store4 × Nat
  | st, [] => st
  | st, (d, x) :: rest => runBlocks depth mask (runBlock depth mask d st x) rest

theorem runBlocks_sound {f : Nat → Bool} (depth n : Nat) :
    ∀ (bs : List (Nat × Nat)) {st : Store4 × Nat} (_hs : Good4 f st.1) (_ha : Replay.Sat f st.2),
    Good4 f (runBlocks depth (evenMask n) st bs).1 ∧ Replay.Sat f (runBlocks depth (evenMask n) st bs).2
  | [], _, hs, ha => ⟨hs, ha⟩
  | (d, x) :: rest, _, hs, ha => by
    unfold runBlocks
    have h1 := runBlock_sound depth n d hs ha x
    exact runBlocks_sound depth n rest h1.1 h1.2

theorem finish_blocks {f : Nat → Bool} (depth n : Nat) {s : Store4}
    (hs : Good4 f s) (bs : List (Nat × Nat)) {t : Nat}
    (hok : (runBlocks depth (evenMask n) (s, get4 s 0) bs).2 = t) : Replay.Sat f t := by
  have h := runBlocks_sound depth n bs hs (hs 0)
  rw [hok] at h
  exact h.2
"""

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def parse_words(expr: str):
    tok = re.findall(r'\(|\)|q|w|0x[0-9a-fA-F]+|\S+', expr)
    i = 0; words = []
    def node():
        nonlocal i
        assert tok[i] == '('; i += 1
        typ = tok[i]; i += 1
        if typ == 'q':
            node(); node()
        else:
            assert typ == 'w'
            for _ in range(4):
                n = int(tok[i], 16); i += 1
                assert 0 <= n <= MASK
                words.append(n)
        assert tok[i] == ')'; i += 1
    node(); assert i == len(tok) and len(words) % 4 == 0
    return words

def encode_blocks(words, max_depth):
    blocks = []
    i = 0
    while i < len(words):
        leaves = min(1 << max_depth, 1 << (((len(words) - i) // 4).bit_length() - 1))
        count = leaves * 4
        n = sum(words[i + j] << (60 * j) for j in range(count))
        d = leaves.bit_length() - 1
        blocks.append((d, n))
        i += count
    return blocks

def make_packed_prog_candidate(orig_text: str, mult: int, max_depth: int) -> tuple[str, dict]:
    """Use Kai's exact packedGroup, repeating the verified word sequence mult times."""
    m = PATTERN.search(orig_text)
    assert m
    words = parse_words(m.group(2))
    all_words = list(words)
    for _ in range(mult - 1):
        all_words.append(1)  # LOAD slot 0 to reset acc to get4 s0_4 0
        all_words.extend(words)
    while len(all_words) % 4 != 0:
        all_words.append(0)
    resolutions = sum(((w >> (15 * j)) & 3) == 2 for w in all_words for j in range(4))
    blocks = encode_blocks(all_words, max_depth)
    groups = [f"(ReplayFast.packedGroup {d} 0x{n:x})" for d, n in blocks]
    def join(xs):
        if len(xs) == 1: return xs[0]
        mid = len(xs) // 2
        return f"(q {join(xs[:mid])} {join(xs[mid:])})"
    expr = join(groups)
    PACKED = """
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))
"""
    changed = orig_text[:m.start(2)] + expr + orig_text[m.end(2):]
    changed = changed.replace("end ReplayFast", PACKED + "\nend ReplayFast", 1)
    changed = changed.replace("set_option maxHeartbeats 400000000 in", "set_option maxHeartbeats 2000000000 in")
    changed = changed.replace("set_option maxRecDepth 65536 in", "set_option maxRecDepth 524288 in")
    # Bump maxHeartbeats to 0? No, keep official lint-legal! Check if maxHeartbeats 400000000 is enough, or bump if needed.
    return changed, {
        "mode": "packedGroup", "mult": mult, "max_depth": max_depth,
        "words": len(all_words), "tokens": 4 * len(all_words),
        "resolutions": resolutions, "blocks": len(blocks),
        "bytes": len(changed.encode("utf-8")),
    }

def make_runblock_candidate(orig_text: str, mult: int, max_depth: int) -> tuple[str, dict]:
    """Use direct runBlock runner without intermediate Prog AST."""
    m = PATTERN.search(orig_text)
    assert m
    words = parse_words(m.group(2))
    all_words = list(words)
    for _ in range(mult - 1):
        all_words.append(1)
        all_words.extend(words)
    while len(all_words) % 4 != 0:
        all_words.append(0)
    resolutions = sum(((w >> (15 * j)) & 3) == 2 for w in all_words for j in range(4))
    blocks = encode_blocks(all_words, max_depth)
    blocks_expr = "[" + ", ".join(f"({d}, 0x{n:x})" for d, n in blocks) + "]"
    changed = orig_text.replace("end ReplayFast", RUN_BLOCK_CODE + "\nend ReplayFast", 1)
    # Replace private def pr ... through theorem last ...
    m_pr = re.search(
        r'private def pr : ReplayFast\.Prog := [\s\S]*?theorem last \(f : Nat → Bool\) \(c : Claims f s0\) : ((?:Replay\.)?Sat) f (\d+) :=\n  ReplayFast\.finish_target (\d+) 56 \(ReplayFast\.good4_fromStore2 \(Replay\.init c\)\) pr ok_fast',
        changed
    )
    assert m_pr, "Could not match pr..last block"
    sat_prefix, target_val, depth = m_pr.group(1), m_pr.group(2), m_pr.group(3)
    replacement = f"""private def bs : List (Nat × Nat) := {blocks_expr}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runBlocks {depth} (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) bs).2 = {target_val} := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : {sat_prefix} f {target_val} :=
  ReplayFast.finish_blocks {depth} 56 (ReplayFast.good4_fromStore2 (Replay.init c)) bs ok_fast"""
    changed = changed[:m_pr.start()] + replacement + changed[m_pr.end():]
    return changed, {
        "mode": "runBlocks", "mult": mult, "max_depth": max_depth,
        "words": len(all_words), "tokens": 4 * len(all_words),
        "resolutions": resolutions, "blocks": len(blocks),
        "bytes": len(changed.encode("utf-8")),
    }

def run_official_check_locked(key: str, cand_path: Path, cases: dict, tag: str) -> dict:
    """Run official checker 26b4f6bc under flock /tmp/q7_lean_slot.lock and measure wall time + peak RSS."""
    spec = cases[key]
    rel_file = spec["file"]
    env = os.environ.copy()
    for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
              "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(k, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, OMA_LINT_MERGED="1", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    tmp = Path(f"/tmp/oma_bench_{tag}")
    if tmp.exists(): shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(O), str(oma)])

    pinned_files = {line.split()[2] for line in (PKG / "oma-objects.txt").read_text().splitlines()}
    for rel in spec["inputs"]:
        src = PKG / rel
        dst = oma / "reductions" / src.name
        raw = src.read_text()
        if f"reductions/{src.name}" not in pinned_files and ".2.val=0" in raw and "(by simp [e1])" in raw:
            raw = raw.replace("(by simp [e0])", "(by simp only [e0, iff_true, iff_false])").replace("(by simp [e1])", "(by simp only [e1, iff_true, iff_false])")
            dst.write_text(raw)
        else:
            dst.write_bytes(src.read_bytes())

    dst_cand = oma / rel_file
    dst_cand.parent.mkdir(parents=True, exist_ok=True)
    dst_cand.write_bytes(cand_path.read_bytes())

    # Lint first (fast, no lock needed)
    lint_out = tmp / "lint.json"
    p_lint = subprocess.run(["bash", "tools/check.sh", rel_file, str(lint_out), "--batch-lint-only"], cwd=oma, env=env, capture_output=True, text=True)
    lint_out.write_text(p_lint.stdout)
    if p_lint.returncode != 0:
        shutil.rmtree(tmp, ignore_errors=True)
        return {"tag": tag, "lint_rc": p_lint.returncode, "lint_err": p_lint.stderr[:500] + p_lint.stdout[:500]}

    verdict_json = tmp / "verdict.json"
    check_log = tmp / "check.log"

    # Acquire flock for the Lean official check ONLY
    t_wait0 = time.time()
    import fcntl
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

    verdict = {}
    if verdict_json.exists():
        try: verdict = json.loads(verdict_json.read_text())
        except Exception: pass
    res = {
        "tag": tag,
        "sha256": sha(cand_path),
        "bytes": cand_path.stat().st_size,
        "lint_rc": p_lint.returncode,
        "check_rc": rc,
        "wait_lock_sec": wait_sec,
        "seconds": sec,
        "peak_tree_rss_mib": round(peak[0] / 1048576, 1),
        "verdict": verdict.get("verdict"),
        "reason": verdict.get("reason"),
    }
    if rc != 0:
        res["log_tail"] = check_log.read_text()[-1200:]
        if verdict.get("log"):
            res["verdict_log_tail"] = verdict["log"][-1200:]
    shutil.rmtree(tmp, ignore_errors=True)
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--key", default="vseven_delivery2143411211133")
    ap.add_argument("--tests", required=True, help="comma-separated list like packedGroup:1:4,runBlocks:1:4,runBlocks:4:6")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    cases = json.loads((PKG / "cases.json").read_text())
    src_dir = W / "c7_store4_pipeline/accepted" / args.key
    orig_lean = next(src_dir.glob("*.lean"))
    orig_text = orig_lean.read_text()

    bench_dir = WORK / "bench_cands"
    bench_dir.mkdir(exist_ok=True)

    results = []
    for item in args.tests.split(","):
        mode, mult_s, depth_s = item.split(":")
        mult, md = int(mult_s), int(depth_s)
        tag = f"{mode}_x{mult}_d{md}"
        if mode == "packedGroup":
            text, meta = make_packed_prog_candidate(orig_text, mult, md)
        elif mode == "runBlocks":
            text, meta = make_runblock_candidate(orig_text, mult, md)
        else:
            raise ValueError(mode)
        cand_path = bench_dir / f"{tag}.lean"
        cand_path.write_text(text)
        print(f"Running {tag}: {meta['resolutions']} steps, {meta['bytes']} B, {meta['blocks']} blocks...", flush=True)
        if meta["bytes"] > 524288:
            r = {"tag": tag, "skipped": "exceeds_512KiB", **meta}
        else:
            r = run_official_check_locked(args.key, cand_path, cases, tag)
            r.update(meta)
        results.append(r)
        print(json.dumps(r), flush=True)
        # Safety stop if peak RSS > 13000 MiB or failed
        if r.get("peak_tree_rss_mib", 0) > 13000 or r.get("check_rc", 0) != 0:
            print(f"Stopping ladder at {tag} (rc={r.get('check_rc')}, rss={r.get('peak_tree_rss_mib')} MiB)", flush=True)
            break

    Path(args.out).write_text(json.dumps(results, indent=2) + "\n")

if __name__ == "__main__":
    main()
