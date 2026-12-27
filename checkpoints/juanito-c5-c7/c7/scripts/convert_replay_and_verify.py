#!/usr/bin/env python3
import hashlib, json, os, re, shutil, subprocess, sys, threading, time
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")
OUT_ROOT = W / "c7_store4_pipeline/accepted"
GEN_ROOT = W / "c7_store4_pipeline/generated"
OUT_ROOT.mkdir(parents=True, exist_ok=True)
GEN_ROOT.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_delivery_work")
from generate_c7_splits import read_bits, combine

bsrc = (W / "build_vseven_21433121_store4.py").read_text()
m_rf = re.search(r'replay_fast_block = """(.*?)"""', bsrc, re.S)
assert m_rf, "Could not extract replay_fast_block"
REPLAY_FAST_BLOCK = m_rf.group(1)

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def parse_store_tree(expr):
    toks = re.findall(r'\(|\)|\.fork|\.tip|leaf|\d+', expr)
    pos = [0]
    def parse():
        t = toks[pos[0]]
        if t == '(':
            pos[0] += 1; res = parse(); assert toks[pos[0]] == ')', toks[pos[0]]; pos[0] += 1; return res
        elif t == '.fork':
            pos[0] += 1; return ('fork', parse(), parse())
        elif t in ('leaf', '.tip'):
            pos[0] += 1; v = int(toks[pos[0]]); pos[0] += 1
            return ('tip', read_bits(7128, v) if t == 'leaf' else v)
        else:
            raise ValueError(f"Unexpected token {t}")
    tree = parse()
    max_idx = [0]
    def walk(node, idx, bit):
        if node[0] == 'tip':
            if idx > max_idx[0]: max_idx[0] = idx
        else:
            walk(node[1], idx, bit * 2)
            walk(node[2], idx + bit, bit * 2)
    walk(tree, 0, 1)
    return tree, max_idx[0]

def get_tree(tree, i):
    while tree[0] == 'fork':
        tree = tree[1] if (i % 2 == 0) else tree[2]
        i //= 2
    return tree[1]

even_mask = ((1 << 7132) - 1) // 3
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

def convert_replay_file(orig_path: Path, out_path: Path):
    txt = orig_path.read_text()
    lines = txt.splitlines(keepends=True)

    idx_reuse = next(i for i, l in enumerate(lines) if l.startswith("namespace Q7.VReach.Reuse"))
    idx_link = next(i for i, l in enumerate(lines) if i > idx_reuse and l.startswith("theorem link "))
    idx_after_s0 = next(i for i, l in enumerate(lines) if i > idx_link and (l.startswith("def a0") or l.startswith("theorem ok0") or l.startswith("set_option")))
    idx_end_reuse = next(i for i, l in enumerate(lines) if i > idx_link and (l.startswith("end Reuse") or l.startswith("end Q7.VReach.Reuse")))

    m_s0 = re.search(r'def s0 : Store := (.*)', txt)
    tree, max_root_idx = parse_store_tree(m_s0.group(1))
    oks = re.findall(r'theorem ok(\d+) : fits \(run (\d+) s\d+ (\d+) \(Replay\.Compact\.unpack \d+ \d+ (\d+)\)\)', txt)
    m_last = re.search(r'theorem last .* : (?:Replay\.)?Sat f (\d+)', txt)
    target_val = int(m_last.group(1))
    sat_prefix = "Replay.Sat" if "Replay.Sat f " in m_last.group(0) else "Sat"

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
        last_use[a] = step_i
        last_use[b] = step_i

    id_to_slot = {i: i for i in range(max_root_idx + 1)}
    sim_store = {i: get_tree(tree, i) for i in range(max_root_idx + 1)}
    nxt = max_root_idx + 1
    free_s = []
    max_sl = nxt
    cur_acc_id = 0
    sim_acc = sim_store[0]
    toks = []
    puts_count = 0

    for step_i, (nid, a, b, vc) in enumerate(live_dag):
        if a == cur_acc_id and b in id_to_slot:
            sb = id_to_slot[b]
            toks.append((sb << 2) | 2)
            sim_acc = res_py(sim_acc, sim_store[sb])
        elif b == cur_acc_id and a in id_to_slot:
            sa = id_to_slot[a]
            toks.append((sa << 2) | 2)
            sim_acc = res_py(sim_acc, sim_store[sa])
        else:
            sa = id_to_slot[a]; sb = id_to_slot[b]
            toks.append((sa << 2) | 1)
            toks.append((sb << 2) | 2)
            sim_acc = res_py(sim_store[sa], sim_store[sb])
        assert sim_acc == vc, f"Sim mismatch at {step_i}"
        cur_acc_id = nid
        for x in set([a, b]):
            if last_use.get(x, -1) == step_i and x in id_to_slot and x > max_root_idx:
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

    new_tail = f"""private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := {prog_expr}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg {depth} (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = {target_val} := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : {sat_prefix} f {target_val} :=
  ReplayFast.finish_target {depth} 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
"""

    ns_name = lines[idx_reuse].strip().split()[1]
    tail_lines = [f"end {ns_name}\n"] + lines[idx_end_reuse+1:]
    new_content = (
        "".join(lines[:idx_reuse])
        + REPLAY_FAST_BLOCK
        + "".join(lines[idx_reuse:idx_after_s0])
        + new_tail
        + "".join(tail_lines)
    )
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
        p.returncode = os.waitstatus_to_exitcode(st)
        stop.set(); th.join()
    return dict(exit=p.returncode, seconds=round(time.time()-t0, 2),
                peak_tree_rss_mib=round(peak[0]/1048576, 1),
                max_process_rss_mib=round(ru.ru_maxrss/1024, 1))

def verify_candidate(key: str, cand_path: Path, cases: dict):
    spec = cases[key]
    rel_file = spec["file"]
    target = spec["target"]
    n_sub = spec["subgoals"]
    p_name, j_idx = target.rsplit(".H", 1)

    env = os.environ.copy()
    for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE",
              "OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
        env.pop(k, None)
    env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
               OMA_FC=str(FC), OMA_LINT_BASE=PIN, OMA_LINT_MERGED="1", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    tmp = Path(f"/tmp/oma_verify_{key}")
    if tmp.exists(): shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    oma = tmp / "oma"
    tests = tmp / "tests"
    tests.mkdir()
    subprocess.check_call(["cp", "-a", str(O), str(oma)])

    def run(args, cwd=oma):
        return subprocess.check_output(args, cwd=cwd, env=env, text=True)

    assert run(["git", "rev-parse", "HEAD"]).strip() == PIN
    assert not run(["git", "status", "--porcelain"]).strip()

    checker_manifest = []
    for line in (PKG / "oma-objects.txt").read_text().splitlines():
        blob, h_pin, f_pin = line.split()
        assert sha(oma / f_pin) == h_pin, f_pin
        assert run(["git", "rev-parse", PIN + ":" + f_pin]).strip() == blob, f_pin
        checker_manifest.append(f"{h_pin}  {f_pin}")

    # Stage proposed ancestors cleanly (same as validate.py)
    # Normalize Lean 4.33.1 Fin.val_eq_zero_iff simp breakage in proposed (unpinned) reductions splitting on .2.val=0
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

    out_dir = OUT_ROOT / key
    if out_dir.exists(): shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True)
    (out_dir / "checker.sha256").write_text("\n".join(checker_manifest) + "\n")
    shutil.copy2(cand_path, out_dir / Path(rel_file).name)
    shutil.copy2(tests / "lineage.json", out_dir / "lineage.json")

    # Official batch-lint-only
    lint_json = tests / "lint.json"
    lint = measured(["bash", "tools/check.sh", rel_file, str(lint_json), "--batch-lint-only"], oma, env, out_dir / "lint.log")
    metrics = dict(key=key, rel_file=rel_file, sha256=h, bytes=cand_path.stat().st_size, oma_commit=PIN, lint=lint)
    if lint["exit"] == 0:
        shutil.copy2(lint_json, out_dir / "lint.json")
        data = json.loads(lint_json.read_text())
        assert data["ok"] and data["file"] == rel_file and data["type"] == "step"
        assert data["target"] == "OMA.R_" + p_name.replace(".", "_") + ".H" + j_idx
        assert data["theorem"] == "OMA.solution" and data["polarity"] == "proof"
        # Stage & check merged ancestry
        imp_d = tests / "imports"
        for nm in ["OMAReductions", "OMAStatements"]: (imp_d / nm).mkdir(parents=True)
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
    print(f"[{key}] bytes={metrics['bytes']} lint={lint['exit']} check={metrics.get('check',{}).get('exit')} sec={metrics.get('check',{}).get('seconds')} rss={metrics.get('check',{}).get('peak_tree_rss_mib')} MiB verdict={metrics.get('verdict')} :: {metrics.get('reason')}", flush=True)
    return metrics

def main():
    keys = sys.argv[1:]
    cases = json.loads((PKG / "cases.json").read_text())
    results = []
    for k in keys:
        orig = PKG / cases[k]["file"]
        cand = GEN_ROOT / Path(cases[k]["file"]).name
        info = convert_replay_file(orig, cand)
        print(f"Converted {k}: orig={info['orig_bytes']} -> new={info['new_bytes']} B, live={info['live_steps']}, slots={info['max_slots']}, depth={info['depth']}", flush=True)
        res = verify_candidate(k, cand, cases)
        results.append(res)
    print(json.dumps(dict(total=len(results), accepted=sum(1 for r in results if r.get("verdict") == "accepted")), indent=2))

if __name__ == "__main__":
    main()
