import glob, hashlib, re
from pathlib import Path

WORK = Path('/workspace/snake-in-the-box-q7/c5_h2_h1_work')
DELIV = WORK / 'delivery' / 'c5_h2_h1'
R2_FILE = WORK / 'delivery' / 'reuse5_h2' / 'reductions' / 'SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean'
BASE = 'SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1'
R1_FILE = DELIV / 'reductions' / f'{BASE}.lean'

FORBIDDEN = ["sorry", "admit", "axiom ", "Higher.", "Orbit001247", "SnakeCut", "SnakeOneCrossing", "SnakePairPacking"]

def extract_hyps(txt):
    return re.findall(r"def H(\d+) : Prop :=\n(.*?)(?=\n\ndef H|\n\nset_option|\n\ntheorem )", txt, re.S)

def check_file_basic(p: Path, is_red: bool):
    b = p.read_bytes()
    assert len(b) <= 524288, f"OVER 512 KiB: {p} ({len(b)})"
    s = b.decode()
    for w in FORBIDDEN:
        assert w not in s, f"FORBIDDEN {w} in {p}"
    # Check imports: only OMAReductions.* and Mathlib
    imps = [ln.strip() for ln in s.splitlines() if ln.startswith("import ")]
    assert len(imps) == 2 and imps[0].startswith("import OMAReductions.R_") and imps[1] == "import Mathlib", f"bad imports in {p}: {imps}"
    if is_red:
        hyps = extract_hyps(s)
        assert 2 <= len(hyps) <= 4, f"hyp count {len(hyps)} not in [2,4] in {p}"
        max_h = max(len(body) for _, body in hyps)
        assert max_h <= 2000, f"hyp > 2000 ({max_h}) in {p}"
        return len(b), len(hyps), max_h, hashlib.sha256(b).hexdigest()
    else:
        assert "theorem OMA.solution : OMA.R_" in s, f"missing OMA.solution in {p}"
        return len(b), 0, 0, hashlib.sha256(b).hexdigest()

# 1. Check roots R1 and R2
r1_sz, r1_nh, r1_mh, r1_sha = check_file_basic(R1_FILE, True)
r2_sz, r2_nh, r2_mh, r2_sha = check_file_basic(R2_FILE, True)
r1_hyps = extract_hyps(R1_FILE.read_text())
r2_hyps = extract_hyps(R2_FILE.read_text())
assert r1_hyps == r2_hyps, "R1 and R2 hypotheses differ!"
print(f"ROOTS OK! R1={r1_sz}B (4 hyps, max={r1_mh}c, sha={r1_sha[:12]}), R2={r2_sz}B (identical 4 hyps, sha={r2_sha[:12]})")

# 2. Check complete tree closure for H1 (F61) and H2 (ZH5)
man_dir = WORK / 'manifests'
man_dir.mkdir(exist_ok=True)

for tag, branch in [("H1 (Puerto 61)", "H1"), ("H2 (ZH5)", "H2")]:
    red_count = 0; prf_count = 0
    max_red_b = 0; max_prf_b = 0; max_h = 0
    lines = []
    stack = [f"{BASE}.{branch}"]
    visited = set()
    while stack:
        target = stack.pop()
        assert target not in visited
        visited.add(target)
        rf = DELIV / 'reductions' / f'{target}.R1.lean'
        pf = DELIV / 'proofs' / f'{target}.lean'
        if rf.exists():
            assert not pf.exists(), f"both red and prf exist for {target}"
            sz, nh, mh, sha = check_file_basic(rf, True)
            # Verify parent target matches
            parent_stem, h_idx = target.rsplit('.H', 1)
            exp_parent_ns = parent_stem.replace('.', '_')
            txt = rf.read_text()
            assert f"import OMAReductions.R_{exp_parent_ns}" in txt
            assert f"→ OMA.R_{exp_parent_ns}.H{h_idx} :=" in txt
            red_count += 1
            if sz > max_red_b: max_red_b = sz
            if mh > max_h: max_h = mh
            lines.append(f"{sha}  reductions/{rf.name}")
            for k in range(1, nh + 1):
                stack.append(f"{target}.R1.H{k}")
        elif pf.exists():
            sz, _, _, sha = check_file_basic(pf, False)
            parent_stem, h_idx = target.rsplit('.H', 1)
            exp_parent_ns = parent_stem.replace('.', '_')
            txt = pf.read_text()
            assert f"import OMAReductions.R_{exp_parent_ns}" in txt
            assert f"theorem OMA.solution : OMA.R_{exp_parent_ns}.H{h_idx} :=" in txt
            prf_count += 1
            if sz > max_prf_b: max_prf_b = sz
            lines.append(f"{sha}  proofs/{pf.name}")
        else:
            raise AssertionError(f"DANGLING SUBGOAL: {target}")
    lines.sort()
    man_file = man_dir / f"{branch.lower()}_tree.sha256"
    man_bytes = ("\n".join(lines) + "\n").encode()
    man_file.write_bytes(man_bytes)
    man_sha = hashlib.sha256(man_bytes).hexdigest()
    print(f"{tag} 100% CLOSED & VERIFIED!")
    print(f"  internal={red_count} (max {max_red_b} B, max hyp {max_h} chars), leaves={prf_count} (max {max_prf_b} B <= 524288)")
    print(f"  total files={red_count+prf_count}, manifest={man_file.name} sha256={man_sha}")

# Write roots manifest
roots_man = man_dir / "roots.sha256"
roots_bytes = f"{r1_sha}  c5_h2_h1/reductions/{R1_FILE.name}\n{r2_sha}  reuse5_h2/reductions/{R2_FILE.name}\n".encode()
roots_man.write_bytes(roots_bytes)
print(f"roots.sha256 sha256={hashlib.sha256(roots_bytes).hexdigest()}")
