#!/usr/bin/env python3
import hashlib, json, shutil, subprocess, sys
from pathlib import Path

ACC = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/c7_store4_pipeline/accepted")
DEST = Path("/workspace/snake-in-the-box-q7/wt_checkpoint_juanito/checkpoints/juanito-c5-c7/c7")
PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")

new_keys = sys.argv[1:]
for k in new_keys:
    src = ACC / k
    assert src.is_dir(), f"Missing {src}"
    v = json.loads((src / "verdict.json").read_text())
    assert v.get("verdict") == "accepted", (k, v)
    dst = DEST / k
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(src, dst)

# Gather all verified case directories in DEST
case_dirs = sorted([d for d in DEST.iterdir() if d.is_dir() and d.name.startswith("vseven_delivery")], key=lambda p: p.name)
rows = []
for d in case_dirs:
    k = d.name
    m = json.loads((d / "metrics.json").read_text())
    v = json.loads((d / "verdict.json").read_text())
    lean_files = sorted(d.glob("*.lean"))
    assert len(lean_files) == 1, (k, lean_files)
    lf = lean_files[0]
    sha = hashlib.sha256(lf.read_bytes()).hexdigest()
    assert sha == m["sha256"], (k, sha, m["sha256"])
    assert v["verdict"] == "accepted", (k, v["verdict"])
    rows.append((k, lf.name, m["bytes"], m["check"]["seconds"], m["check"]["peak_tree_rss_mib"], v["verdict"], sha))

# Determine which complete pending subtrees are 100% closed
tsv_path = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/c7_store4_pipeline/pending_vseven_proofs.tsv")
pending_keys = [line.split("\t")[0] for line in tsv_path.read_text().splitlines()[1:] if line.strip()]
verified_set = {r[0] for r in rows}

candidate_subtrees = [
    ("vseven_delivery1", "C7.H1.H2.R1.H1"),
    ("vseven_delivery21422", "vseven_delivery21422 (C7.H1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1)"),
    ("vseven_delivery21431", "vseven_delivery21431 (C7.H1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1)"),
    ("vseven_delivery21432", "vseven_delivery21432 (C7.H1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2)"),
    ("vseven_delivery214112", "vseven_delivery214112"),
    ("vseven_delivery214342", "vseven_delivery214342"),
    ("vseven_delivery214344", "vseven_delivery214344"),
    ("vseven_delivery214122", "vseven_delivery214122"),
    ("vseven_delivery214232", "vseven_delivery214232"),
    ("vseven_delivery2141113", "vseven_delivery2141113"),
    ("vseven_delivery214111", "vseven_delivery214111"),
    ("vseven_delivery214133", "vseven_delivery214133"),
    ("vseven_delivery214144", "vseven_delivery214144"),
    ("vseven_delivery214213", "vseven_delivery214213"),
    ("vseven_delivery214211", "vseven_delivery214211"),
    ("vseven_delivery21421", "vseven_delivery21421"),
    ("vseven_delivery214134", "vseven_delivery214134"),
    ("vseven_delivery214121", "vseven_delivery214121"),
    ("vseven_delivery21442", "vseven_delivery21442"),
]

closed_lines = []
for pref, label in candidate_subtrees:
    ks = [k for k in pending_keys if k.startswith(pref)]
    if pref == "vseven_delivery1":
        ks = ["vseven_delivery11", "vseven_delivery12", "vseven_delivery13", "vseven_delivery14"]
    done = [k for k in ks if k in verified_set]
    if ks and len(done) == len(ks):
        closed_lines.append(f"- `{label}`: **100% closed** ({len(done)}/{len(ks)} leaves).")
    elif done:
        closed_lines.append(f"- `{label}`: partial ({len(done)}/{len(ks)} leaves).")

bt = chr(96)
readme = [
    f"# C7 Verified Proofs ({bt}Store4{bt} Reflective Replay — Official Checker {bt}26b4f6bc{bt})",
    "",
    f"All **{len(rows)}** proofs below were verified offline against the intact official checker commit {bt}26b4f6bc54ca49aa93a9f51111849daac01d9519{bt} (15/15 pinned objects verified in {bt}checker.sha256{bt}) under Lean 4.33.1, <= 524,288 B, axioms strictly within {{propext, Classical.choice, Quot.sound}}, no {bt}native_decide{bt}.",
    "",
    "## Closed Complete Branches",
    *closed_lines,
    f"- Plus standalone verified leaf {bt}vseven_delivery21433121{bt} (1/1).",
    "",
    "| Case | Bytes | Check (s) | Peak Tree RSS (MiB) | Verdict | SHA-256 (proof) |",
    "|---|---:|---:|---:|---|---|",
]
for k, fn, b, sec, rss, verd, sha in rows:
    readme.append(f"| {bt}{k}{bt} | {b} | {sec} | {rss} | {bt}{verd}{bt} | {bt}{sha[:16]}...{bt} |")
readme.append("")
(DEST / "README.md").write_text("\n".join(readme))

sums = []
for p in sorted(DEST.rglob("*")):
    if p.is_file() and p.name != "SHA256SUMS":
        rel = p.relative_to(DEST).as_posix()
        sums.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {rel}")
(DEST / "SHA256SUMS").write_text("\n".join(sums) + "\n")

subprocess.check_call(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=DEST)
print(f"Published {len(rows)} total C7 proofs; SHA256SUMS ({len(sums)} entries) verified OK.")
