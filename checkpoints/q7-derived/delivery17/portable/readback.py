"""Check private output on disk and elaborate actual fragment samples using pinned Lean."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from trace import sha

here = Path(__file__).resolve().parent


def verify(group, staging, out):
    d = out/group
    bank = staging/"ExactBridges"
    roots = (bank/group/"root_ids").read_text().splitlines()
    ordered = [line.split()[1] for line in roots]
    assert ordered == re.findall(r"Valid f (\d+)", (bank/(group+"Roots.lean")).read_text(encoding="utf8"))
    tags = [group+"Roots"]+(bank/(group+".jobs")).read_text().splitlines()
    assert len(set(tags)) == 10
    for tag in tags:
        assert re.fullmatch(group+r"(Roots|[LR]{3}Proof|Bridge)", tag)
        manifest = (bank/(tag+".ok")).read_text().splitlines()
        assert len(manifest) == 3
        for row in manifest:
            digest, name = row.split()
            assert name in [tag+e for e in (".lean", ".olean", ".log")]
            assert sha(bank/name) == digest
        log = (bank/(tag+".log")).read_text(encoding="utf8")
        assert "sorryAx" not in log and "error:" not in log
        if tag != group+"Roots":
            audits = re.findall(r"depends on axioms: \[([^\]]+)\]", log)
            assert audits and all(set(a.split(", ")) <= {"propext","Classical.choice","Quot.sound"} for a in audits)
    report = json.loads((here.parent/"boundaries-six"/(group+".boundary.json")).read_text())
    stats = json.loads((d/"stats.json").read_text())
    assert stats["roots"] == len(ordered) and stats["port"] == group
    assert stats["goal"] == int((bank/group/"trim.log").read_text().splitlines()[1].split()[1])
    assert stats["resolutions"] == report["resolutions"]
    assert sha(d/"index.json") == stats["index_sha256"]
    index = json.loads((d/"index.json").read_text())
    assert len(index) == stats["frontiers"]
    largest = max(index, key=lambda rec: rec["chunks"])
    source = (here/"Fragments.lean").read_text(encoding="utf8")
    count = longest = 0
    for ref, row in zip(report["frontiers"], index, strict=True):
        assert row["step"] == ref["step"]
        p = d/(str(row["step"])+".txt")
        assert sha(p) == row["sha256"]
        parts = p.read_text(encoding="utf8").splitlines()
        assert len(parts) == row["chunks"]
        longest = max(longest, max(map(len, parts)))
        count += len(parts)
        lists = [s.split(" ∈ (")[1].split(" : List Nat")[0] for s in parts]
        packed = "["+",".join(item[1:-1] for item in lists)+"]"
        assert hashlib.sha256(packed.encode()).hexdigest() == ref["sha256"]
        if row in (index[0], largest, index[-1]):
            for i in (0, -1):
                source += f"\nexample (f : Nat → Bool) : ({parts[i]}) f ↔ Boundary.holds f {lists[i]} := Iff.rfl\n"
    assert count == stats["fragments"] and longest == stats["max_chars"] <= 2000
    target = d/"Readback.lean"
    target.write_bytes(source.encode())
    subprocess.run(["lean", "-j1", "-s65536", str(target)], check=True)
    print(group, "verified", len(ordered), "roots,", len(index), "cuts,", count, "fragments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert "4.33.1" in subprocess.check_output(["lean", "--version"], text=True)
    staging, out = (Path(s).resolve() for s in sys.argv[1:3])
    assert not out.is_relative_to(here.parents[3])
    for group in sys.argv[3:]:
        assert group in ("R7", "R21")
        verify(group, staging, out)
