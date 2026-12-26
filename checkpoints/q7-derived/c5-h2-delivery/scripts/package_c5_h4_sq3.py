#!/usr/bin/env python3
"""Generate SHA-256 manifests, bottom-up batch plans, and private tar.gz backups for C5 H4 + sq3_missing."""
import hashlib, json, os, subprocess, tarfile, time
from pathlib import Path
from collections import defaultdict

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
OUT = WORK / "delivery_c5_closure"
PROOFS = WORK / "h4_proofs"
BACKUPS = Path("/workspace/snake-in-the-box-q7/private_backups")
MAN_DIR = WORK / "manifests_c5_closure"
MAN_DIR.mkdir(parents=True, exist_ok=True)
(MAN_DIR / "batches_sq3").mkdir(exist_ok=True)
(MAN_DIR / "batches_h4_s1").mkdir(exist_ok=True)

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def make_bottom_up_batches(rel_files, hashes, prefix, out_dir, max_per_batch=300):
    """Order strictly bottom-up: deepest files first (leaves before parents), split into batches <= max_per_batch."""
    # Depth = number of '.R1' + (1 if leaf else 0), descending guarantees every child appears before its parent!
    def sort_key(rel):
        stem = Path(rel).stem
        is_red = stem.endswith(".R1")
        depth = stem.count(".R1") * 2 + (0 if is_red else 1)
        return (-depth, rel)
    ordered = sorted(rel_files, key=sort_key)
    # Verify strict dependency order: for every reduction stem, all its children (.Hk or .Hk.R1) appear earlier
    pos = {Path(r).stem: i for i, r in enumerate(ordered)}
    dep_viols = 0
    for r in ordered:
        st = Path(r).stem
        if st.endswith(".R1"):
            # check parent
            parts = st.rsplit(".", 2)
            if len(parts) == 3 and parts[2] == "R1":
                p_stem = parts[0]
                if p_stem in pos and pos[st] > pos[p_stem]:
                    dep_viols += 1
        else:
            parts = st.rsplit(".", 1)
            if len(parts) == 2:
                p_stem = parts[0]
                if p_stem in pos and pos[st] > pos[p_stem]:
                    dep_viols += 1
    assert dep_viols == 0, f"Dependency violations: {dep_viols}"

    batches_meta = []
    for bi in range(0, len(ordered), max_per_batch):
        chunk = ordered[bi:bi + max_per_batch]
        bnum = bi // max_per_batch + 1
        bname = f"{prefix}_batch_{bnum:02d}.sha256"
        lines = [f"{hashes[r]}  {r}" for r in chunk]
        (out_dir / bname).write_text("\n".join(lines) + "\n")
        n_red = sum(1 for r in chunk if r.endswith(".R1.lean"))
        n_leaf = len(chunk) - n_red
        batches_meta.append({
            "batch": bnum,
            "manifest": f"batches_{prefix}/{bname}",
            "files": len(chunk),
            "reductions": n_red,
            "leaves": n_leaf,
        })
    return batches_meta

t0 = time.time()

# 1. sq3_missing (2,257 files)
sq3_files = sorted(OUT.glob("sq3_missing/*.lean"))
sq3_rels = [str(f.relative_to(OUT)) for f in sq3_files]
sq3_hashes = {str(f.relative_to(OUT)): sha256_file(f) for f in sq3_files}
sq3_man = MAN_DIR / "sq3_missing_2257.sha256"
sq3_man.write_text("\n".join(f"{sq3_hashes[r]}  {r}" for r in sq3_rels) + "\n")
(BACKUPS / "sq3_missing_2257.sha256").write_text(sq3_man.read_text())
sq3_batches = make_bottom_up_batches(sq3_rels, sq3_hashes, "sq3", MAN_DIR / "batches_sq3", max_per_batch=300)
(MAN_DIR / "sq3_batches.json").write_text(json.dumps({
    "total_files": len(sq3_rels),
    "reductions": sum(1 for r in sq3_rels if r.endswith(".R1.lean")),
    "leaves": sum(1 for r in sq3_rels if not r.endswith(".R1.lean")),
    "batches": sq3_batches,
}, indent=2) + "\n")
print(f"[1/4] sq3_missing manifest: {len(sq3_rels)} files, {len(sq3_batches)} batches ({time.time()-t0:.1f}s)", flush=True)

# 2. h4_s1 + 5 decomposition roots (11,207 files)
h4_files = sorted((OUT / "h4").rglob("*.lean"))
h4_rels = [str(f.relative_to(OUT)) for f in h4_files]
h4_hashes = {str(f.relative_to(OUT)): sha256_file(f) for f in h4_files}
h4_man = MAN_DIR / "h4_s1_11207.sha256"
h4_man.write_text("\n".join(f"{h4_hashes[r]}  {r}" for r in h4_rels) + "\n")
(BACKUPS / "h4_s1_11207.sha256").write_text(h4_man.read_text())
h4_batches = make_bottom_up_batches(h4_rels, h4_hashes, "h4_s1", MAN_DIR / "batches_h4_s1", max_per_batch=300)
(MAN_DIR / "h4_s1_batches.json").write_text(json.dumps({
    "total_files": len(h4_rels),
    "reductions": sum(1 for r in h4_rels if r.endswith(".R1.lean")),
    "leaves": sum(1 for r in h4_rels if not r.endswith(".R1.lean")),
    "batches": h4_batches,
}, indent=2) + "\n")
print(f"[2/4] h4_s1 manifest: {len(h4_rels)} files, {len(h4_batches)} batches ({time.time()-t0:.1f}s)", flush=True)

# 3. h4_s3 RUP-verified LRAT proofs (9 cases x 3 files = 27 files)
S3_NAMES = [
    "H4_S3_31_55", "H4_S3_31_7", "H4_S3_31_19", "H4_S3_31_21",
    "H4_S3_21_7", "H4_S3_21_22", "H4_S3_21_25", "H4_S3_7_11", "H4_S3_7_19",
]
s3_rels = []
s3_hashes = {}
for name in sorted(S3_NAMES):
    for ext in [".cnf", ".lrat", ".meta.json"]:
        p = PROOFS / f"{name}{ext}"
        assert p.exists(), f"Missing {p}"
        rel = f"h4_proofs/{name}{ext}"
        s3_rels.append(rel)
        s3_hashes[rel] = sha256_file(p)
s3_man = MAN_DIR / "h4_s3_lrat_27.sha256"
s3_man.write_text("\n".join(f"{s3_hashes[r]}  {r}" for r in s3_rels) + "\n")
(BACKUPS / "h4_s3_lrat_27.sha256").write_text(s3_man.read_text())
print(f"[3/4] h4_s3_lrat manifest: {len(s3_rels)} files ({time.time()-t0:.1f}s)", flush=True)

# 4. Create compressed tar.gz private backups using pigz/gzip via tar (fast!)
def make_tar(tar_path: Path, cwd: Path, items: list):
    cmd = ["tar", "-czf", str(tar_path), "-C", str(cwd)] + items
    subprocess.run(cmd, check=True)
    h = sha256_file(tar_path)
    (tar_path.parent / f"{tar_path.name}.sha256").write_text(f"{h}  {tar_path.name}\n")
    return tar_path.stat().st_size, h

sq3_tar = BACKUPS / "c5_sq3_missing_2257_2026-12-26.tar.gz"
sz_sq3, h_sq3 = make_tar(sq3_tar, OUT, ["sq3_missing"])
print(f"[4a] {sq3_tar.name}: {sz_sq3:,} B  sha256={h_sq3} ({time.time()-t0:.1f}s)", flush=True)

h4_tar = BACKUPS / "c5_h4_s1_11207_2026-12-26.tar.gz"
sz_h4, h_h4 = make_tar(h4_tar, OUT, ["h4"])
print(f"[4b] {h4_tar.name}: {sz_h4:,} B  sha256={h_h4} ({time.time()-t0:.1f}s)", flush=True)

s3_tar = BACKUPS / "c5_h4_s3_lrat_9cases_2026-12-26.tar.gz"
sz_s3, h_s3 = make_tar(s3_tar, WORK, s3_rels)
print(f"[4c] {s3_tar.name}: {sz_s3:,} B  sha256={h_s3} ({time.time()-t0:.1f}s)", flush=True)

summary = {
    "sq3_missing": {
        "cases_closed": 13,
        "files": len(sq3_rels),
        "reductions": sum(1 for r in sq3_rels if r.endswith(".R1.lean")),
        "leaves": sum(1 for r in sq3_rels if not r.endswith(".R1.lean")),
        "batches": len(sq3_batches),
        "manifest": "sq3_missing_2257.sha256",
        "manifest_sha256": sha256_file(sq3_man),
        "archive": sq3_tar.name,
        "archive_bytes": sz_sq3,
        "archive_sha256": h_sq3,
    },
    "h4_s1_and_roots": {
        "decomposition_roots": 5,
        "slack1_cases_closed_lean": 6,
        "files": len(h4_rels),
        "reductions": sum(1 for r in h4_rels if r.endswith(".R1.lean")),
        "leaves": sum(1 for r in h4_rels if not r.endswith(".R1.lean")),
        "batches": len(h4_batches),
        "manifest": "h4_s1_11207.sha256",
        "manifest_sha256": sha256_file(h4_man),
        "archive": h4_tar.name,
        "archive_bytes": sz_h4,
        "archive_sha256": h_h4,
    },
    "h4_s3_lrat": {
        "slack3_cases_unsat_rup_verified": 9,
        "files": len(s3_rels),
        "manifest": "h4_s3_lrat_27.sha256",
        "manifest_sha256": sha256_file(s3_man),
        "archive": s3_tar.name,
        "archive_bytes": sz_s3,
        "archive_sha256": h_s3,
    },
}
(MAN_DIR / "c5_closure_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print("DONE! Total elapsed:", round(time.time() - t0, 1), "s")
