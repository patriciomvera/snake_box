#!/usr/bin/env python3
import hashlib, json, os, re, shutil, subprocess, sys, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
P_ORIG = W / "oma_check_tmp/pkg"
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
REPO_Q7 = Path("/workspace/snake-in-the-box-q7/git_delivery_branch/checkpoints/q7-terminal")
OUT_ROOT = W / "c7_store4_pipeline/accepted"
OUT_ROOT.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_delivery_work")
from generate_c7_splits import read_bits, combine

# Extract the proven ReplayFast block directly from build_vseven_21433121_store4.py
bsrc = (W / "build_vseven_21433121_store4.py").read_text()
m_rf = re.search(r'replay_fast_block = """(.*?)"""', bsrc, re.S)
assert m_rf, "Could not extract replay_fast_block"
REPLAY_FAST_BLOCK = m_rf.group(1)

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def parse_store_tree(expr):
    toks = re.findall(r'\(|\)|\.fork|\.tip|node|tip|leaf|\d+', expr)
    pos = [0]
    def parse():
        t = toks[pos[0]]
        if t == '(':
            pos[0] += 1; res = parse(); assert toks[pos[0]] == ')', toks[pos[0]]; pos[0] += 1; return res
        elif t in ('.fork', 'node'):
            pos[0] += 1; return ('fork', parse(), parse())
        elif t in ('leaf', '.tip', 'tip'):
            pos[0] += 1; v = int(toks[pos[0]]); pos[0] += 1
            if t == 'leaf':
                return ('tip', read_bits(7128, v))
            elif t == 'tip':
                m = 0; vv = v
                for _ in range(12):
                    if vv == 0: break
                    m |= (1 << (vv % 8192)); vv //= 8192
                return ('tip', m)
            else:
                return ('tip', v)
        else:
            raise ValueError(f"Unexpected token {t} at {pos[0]}")
    tree = parse()
    max_idx = [0]
    def walk(nd, idx, bit):
        if nd[0] == 'tip':
            if idx > max_idx[0]: max_idx[0] = idx
        else:
            walk(nd[1], idx, bit * 2)
            walk(nd[2], idx + bit, bit * 2)
    walk(tree, 0, 1)
    return tree, max_idx[0]

def get_tree(tree, i):
    while tree[0] == 'fork':
        tree = tree[1] if (i % 2 == 0) else tree[2]
        i //= 2
    return tree[1]

even_mask = ((1 << 7168) - 1) // 3
def res_py(x, y):
    m = (x & (y >> 1)) & even_mask
    if m != 0:
        p = m ^ (m & (m - 1))
        return (x ^ p) | (y ^ (p * 2))
    m2 = ((x >> 1) & y) & even_mask
    if m2 != 0:
        p = m2 ^ (m2 & (m2 - 1))
        return (y ^ p) | (x ^ (p * 2))
    return x | y

def convert_vsplit(orig_path: Path, out_path: Path):
    txt = orig_path.read_text()
    lines = txt.splitlines(keepends=True)
    idx_vs = next(i for i, l in enumerate(lines) if l.startswith("namespace VSplit"))
    idx_end_vs = next(i for i, l in enumerate(lines) if l.startswith("end VSplit"))

    m_a0 = re.search(r'^def a0 : Store := (.*)', txt, re.M)
    assert m_a0, "No def a0 : Store"
    tree, max_root_idx = parse_store_tree(m_a0.group(1))

    oks = re.findall(r'theorem ok(\d+) : fits \(run (\d+) s\d+ (\d+) \(Replay\.Compact\.unpack \d+ \d+ (\d+)\)\)', txt)
    m_last = re.search(r'theorem last .* : Sat f (\d+)', txt)
    assert m_last, "No theorem last"
    target_val = int(m_last.group(1))

    vals = {}
    def get_v(i): return vals[i] if i in vals else get_tree(tree, i)

    dag = []
    for ok_idx, n_s, idx_s, code_s in oks:
        n = int(n_s); idx = int(idx_s); c = int(code_s)
        for k in range(n):
            i = idx + k; tag = c % 4
            if tag == 0: a, b = i - 1, (c // 4) % 32768; c //= 131072
            elif tag == 1: a, b = (c // 4) % 32768, i - 1; c //= 131072
            else: w = (c // 4) % 1073741824; a, b = w % 32768, w // 32768; c //= 4294967296
            va, vb = get_v(a), get_v(b)
            vc = combine(va, vb)
            assert vc == res_py(va, vb)
            vals[i] = vc
            dag.append((i, a, b, vc))

    goal_id = next(nid for nid, a, b, vc in reversed(dag) if vc == target_val)
    dag_map = {nid: (a, b, vc) for nid, a, b, vc in dag}
    live = set()
    stack = [goal_id]
    while stack:
        u = stack.pop()
        if u in live or u not in dag_map: continue
        live.add(u)
        a, b, _ = dag_map[u]
        stack.append(a); stack.append(b)
    live_dag = [(nid, a, b, vc) for nid, a, b, vc in dag if nid in live]

    use_cnt = {}; last_use = {}
    for step_i, (nid, a, b, _) in enumerate(live_dag):
        use_cnt[a] = use_cnt.get(a, 0) + 1
        use_cnt[b] = use_cnt.get(b, 0) + 1
        last_use[a] = step_i; last_use[b] = step_i

    roots = {x for _, a, b, _ in live_dag for x in (a, b) if x not in dag_map}
    id_to_slot = {r: r for r in roots}
    free_s = [i for i in range(max_root_idx + 1) if i not in roots]
    nxt = max_root_idx + 1
    max_sl = nxt
    toks = []
    cur_acc_id = -1
    puts_count = 0

    sim_store = {r: get_tree(tree, r) for r in roots}
    sim_acc = get_tree(tree, 0)

    for step_i, (nid, a, b, vc) in enumerate(live_dag):
        if a == cur_acc_id:
            sb = id_to_slot[b]
            toks.append((sb << 2) | 2)
            sim_acc = res_py(sim_acc, sim_store[sb])
        elif b == cur_acc_id:
            sa = id_to_slot[a]
            toks.append((sa << 2) | 2)
            sim_acc = res_py(sim_acc, sim_store[sa])
        else:
            sa, sb = id_to_slot[a], id_to_slot[b]
            toks.append((sa << 2) | 1)
            toks.append((sb << 2) | 2)
            sim_acc = res_py(sim_store[sa], sim_store[sb])
        assert sim_acc == vc, f"Sim mismatch at {step_i}"
        cur_acc_id = nid
        for x in set([a, b]):
            if last_use.get(x, -1) == step_i and x in id_to_slot:
                free_s.append(id_to_slot.pop(x))
        need_put = False
        if nid != goal_id:
            if use_cnt.get(nid, 0) > 1:
                need_put = True
            elif step_i + 1 < len(live_dag):
                na, nb = live_dag[step_i + 1][1], live_dag[step_i + 1][2]
                if na != nid and nb != nid:
                    need_put = True
        if need_put:
            dst = free_s.pop() if free_s else nxt
            if dst == nxt: nxt += 1
            if nxt > max_sl: max_sl = nxt
            id_to_slot[nid] = dst
            sim_store[dst] = sim_acc
            toks.append((dst << 2) | 3)
            puts_count += 1

    assert sim_acc == target_val
    depth = 6 if max_sl <= 4096 else 7

    words = []
    for i in range(0, len(toks), 4):
        w = 0
        for j in range(4):
            if i + j < len(toks): w |= (toks[i + j] << (15 * j))
        words.append(w)
    while len(words) % 4 != 0: words.append(0)
    leaves = [f"(w 0x{words[i]:x} 0x{words[i+1]:x} 0x{words[i+2]:x} 0x{words[i+3]:x})" for i in range(0, len(words), 4)]
    def mk_tree(arr):
        if len(arr) == 1: return arr[0]
        mid = len(arr) // 2
        return f"(q {mk_tree(arr[:mid])} {mk_tree(arr[mid:])})"
    prog_expr = mk_tree(leaves)

    # Note: in VSplit, a0 is in scope (from earlier outside VSplit)
    new_vsplit = f"""namespace VSplit
open Replay
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
def s0 := a0
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := {prog_expr}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg {depth} (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = {target_val} := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f {target_val} :=
  ReplayFast.finish_target {depth} 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
"""

    new_content = (
        "".join(lines[:idx_vs])
        + REPLAY_FAST_BLOCK
        + "\n"
        + new_vsplit
        + "".join(lines[idx_end_vs:])
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(new_content)
    return dict(orig_bytes=orig_path.stat().st_size, new_bytes=out_path.stat().st_size,
                live_steps=len(live_dag), puts=puts_count, max_slots=max_sl, depth=depth,
                tokens=len(toks), sha256=sha(out_path))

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
                                procs[int(d)] = (int(rest[1]), int(rest[21]) * os.sysconf("SC_PAGE_SIZE"))
                            except Exception: pass
                    tree = {p.pid}
                    changed = True
                    while changed:
                        changed = False
                        for pid, (ppid, _) in procs.items():
                            if ppid in tree and pid not in tree:
                                tree.add(pid); changed = True
                    total = sum(procs[x][1] for x in tree if x in procs)
                    peak[0] = max(peak[0], total)
                except Exception: pass
                stop.wait(0.25)
        th = threading.Thread(target=sample); th.start()
        _, st, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(st)
        stop.set(); th.join()
    return dict(exit=p.returncode, seconds=round(time.time()-t0, 2),
                peak_tree_rss_mib=round(peak[0]/1048576, 1),
                max_process_rss_mib=round(ru.ru_maxrss/1024, 1))

def verify_case(key: str, cand_path: Path, rel_file: str):
    env = os.environ.copy()
    for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE","OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(k, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    tmp = Path(f"/tmp/oma_verify_{key}")
    if tmp.exists(): shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    subprocess.check_call(["cp", "-a", str(O), str(oma)])

    def run(args, cwd=None):
        return subprocess.check_output(args, cwd=cwd, env=env, text=True)

    assert run(["git", "rev-parse", "HEAD"], oma).strip() == PIN
    assert not run(["git", "status", "--porcelain"], oma).strip()

    # Verify all 15 OMA objects
    checker_manifest = []
    for line in (P_ORIG / "oma-objects.txt").read_text().splitlines():
        blob, h, f = line.split()
        assert sha(oma / f) == h, f
        assert run(["git", "rev-parse", PIN + ":" + f], oma).strip() == blob, f
        checker_manifest.append(f"{h}  {f}")

    # Update candidate in P_ORIG (only this key) cleanly
    h = sha(cand_path)
    shutil.copy2(cand_path, P_ORIG / rel_file)
    cases = json.loads((P_ORIG / "cases.json").read_text())
    cases[key]["sha256"] = h
    (P_ORIG / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")

    def update(manifest, files):
        out = []
        for line in (P_ORIG / manifest).read_text().splitlines():
            parts = line.split("  ", 1)
            if len(parts) == 2 and parts[1] in files:
                out.append(sha(P_ORIG / parts[1]) + "  " + parts[1])
            else:
                out.append(line)
        (P_ORIG / manifest).write_text("\n".join(out) + "\n")

    update("candidates.sha256", {rel_file})
    update("SHA256SUMS", {rel_file, "cases.json", "candidates.sha256"})
    run(["sha256sum", "--quiet", "-c", "SHA256SUMS"], P_ORIG)

    out_dir = OUT_ROOT / key
    if out_dir.exists(): shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True)
    (out_dir / "checker.sha256").write_text("\n".join(checker_manifest) + "\n")
    shutil.copy2(cand_path, out_dir / Path(rel_file).name)

    lint = measured(["python3", "-B", str(P_ORIG / "validate.py"), str(oma), str(tmp / "tests"), key], oma, env, out_dir / "lint.log")
    metrics = dict(key=key, rel_file=rel_file, sha256=h, bytes=cand_path.stat().st_size, oma_commit=PIN, lint=lint)
    if lint["exit"] == 0:
        ident = (tmp / "tests/identifier").read_text().strip()
        assert (oma / rel_file).read_bytes() == cand_path.read_bytes()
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
    print(f"[{key}] bytes={metrics['bytes']} lint={lint['exit']} check={metrics.get('check',{}).get('exit')} sec={metrics.get('check',{}).get('seconds')} rss={metrics.get('check',{}).get('peak_tree_rss_mib')} MiB verdict={metrics.get('verdict')} :: {metrics.get('reason')}", flush=True)
    return metrics

def main():
    targets = [
        ("vseven_delivery11", "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.lean", True),
        ("vseven_delivery12", "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean", True),
        ("vseven_delivery13", "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.lean", True),
        ("vseven_delivery14", "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.lean", False),
    ]
    results = []
    for key, rel, do_conv in targets:
        orig = REPO_Q7 / rel
        if do_conv:
            cand = W / "c7_store4_pipeline/generated" / Path(rel).name
            info = convert_vsplit(orig, cand)
            print(f"Converted {key}: {info}", flush=True)
        else:
            cand = orig
        res = verify_case(key, cand, rel)
        results.append(res)
    (OUT_ROOT / "vseven_delivery1_summary.json").write_text(json.dumps(results, indent=2) + "\n")

if __name__ == "__main__":
    main()
