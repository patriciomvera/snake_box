"""Check public files and, if supplied, the two private ZIPs without extracting them."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZipFile

here = Path(__file__).resolve().parent
repo = here.parents[1]
base = here.parent / "h2-6687"
high = base / "r2/high"
checks = high / "closure/evidence"


def match(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {name}")


def pairs(manifest):
    for line in manifest.read_text().splitlines():
        h, name = line.split("  ", 1)
        yield name, h


def verify(directory):
    for name, h in pairs(directory / "SHA256SUMS"):
        match((directory / name).read_bytes(), h, name)


def verify_map(kind, path, pins):
    rows = {}
    for line in (here / (kind + ".tsv")).read_text().splitlines():
        h, item, local = line.split("\t")
        if item in rows:
            raise SystemExit(f"Repeated mapping for {item}")
        f = (repo / local).resolve()
        if not f.is_relative_to(repo):
            raise SystemExit(f"Path outside the repository: {local}")
        match(f.read_bytes(), h, local)
        rows[item] = h
    print(f"{kind}: {len(rows)} public file mappings verified")
    if path is None:
        return
    key = {"consumer": "Q7-H2-local-final.zip", "producer": "Q7-bank-producers.zip"}[kind]
    match(path.read_bytes(), pins[key], key)
    with ZipFile(path) as z:
        for item, h in rows.items():
            match(z.read(item), h, item)
        if kind == "producer":
            lines = (base / "manifests/private-inputs.sha256").read_bytes().splitlines(keepends=True)
            higher = b"".join(x for x in lines if x.split()[1].startswith(b"higher/"))
            board = b"".join(x for x in lines if x.split()[1] == b"BoardMath.tar.zst")
            if z.read("EXTERNAL.sha256") != board + higher or z.read(
                "lts-counts/units/highmod/nativeNext/private-inputs.sha256"
            ) != higher:
                raise SystemExit("Producer input pins differ from the public manifest")
        for name in z.namelist():
            if name.endswith((".lean", ".py", ".sh", ".c", ".names")) and name not in rows:
                raise SystemExit(f"Missing public source for {name}")
    print(f"{key} and its mapped sources verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--consumer", type=Path)
    parser.add_argument("--producer", type=Path)
    args = parser.parse_args()
    for root in (here, high, here / "producer/reader/deps"):
        verify(root)
    pins = dict(pairs(checks / "Q7-H2-SHA256SUMS"))
    for kind in ("consumer", "producer", "lower"):
        verify_map(kind, getattr(args, kind, None), pins)
    evidence = (checks / "checked-AuditBound.log").read_text().splitlines()
    for expected in (
        "OMA guard: ok",
        "checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50",
        "'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ):
        if expected not in evidence:
            raise SystemExit(f"Missing audit line: {expected}")
    print("File integrity and recorded audit verified. No Lean execution.")


if __name__ == "__main__":
    main()
