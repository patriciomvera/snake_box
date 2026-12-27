"""Rebuild only the archived C4 blocks, and bind them to the five actual children."""
import argparse
from array import array
from pathlib import Path
import json
import re
import subprocess
import sys
from trace import graph, sha

here = Path(__file__).resolve().parent
terminal = here.parents[2]/"q7-terminal"
codes = dict(zip(("4221", "4222", "4223", "42241"), (
    "003456", "013446", "123444", "344456")))
pins = [
    "51d3350bd8d26f72759d1fa770d55cfc7004e53912cfaafcbdcbb48259c79be9",
    "ca9dfd431d26c0df915a1cd862bd7cd6b8e9a9f5ec2a4f935cdc10df41108cc8",
    "d13c4ea093b36ee524c68399a9f573894127040d9201d9d6fd9938a87bc03c86",
    "6d307dbd6eacfc2730b265f50f9a879a2917334c624e41562b9e4760ebe7e634"]


def blocks(p, dest):
    base, masks, A, B, K, vis, goal, roots = graph(p, dest)
    count = array("I", [0])*len(A)
    for i in range(len(base), len(A)):
        if vis[i]:
            count[A[i]] += 1
            count[B[i]] += 1
    todo, defined, pending = {}, set(), set()
    size, part, f = 0, 0, None
    out = dest/"parts"
    out.mkdir(exist_ok=True)
    for i in range(len(base), len(A)):
        if not vis[i]:
            continue
        seq = todo.pop(A[i], []) + todo.pop(B[i], []) + [i]
        if count[i] == 1:
            todo[i] = seq
            continue
        for j in seq:
            if not f or (size > 80000 and not pending):
                if f:
                    f.close()
                part += 1
                f = (out/f"{part:03d}").open("wb")
                size, defined = 0, set()
            for x in A[j], B[j]:
                if x in pending:
                    pending.remove(x)
                elif x not in defined:
                    f.write(f"{x} {masks[x]}\n".encode())
                    defined.add(x)
            if count[j] == 1:
                pending.add(j)
            f.write(f"{j} {masks[j]} {A[j]} {B[j]} {K[j]} {int(count[j]!=1)}\n".encode())
            size += 1
    f.close()
    masks.close()
    assert not todo and not pending
    rows = (p/"PARTS.sha256").read_text().splitlines()
    assert len(rows) == part
    for line in rows:
        h, name = line.split()
        assert sha(dest/name) == h, name
    return dict(goal=goal, roots=len(roots), blocks=part, manifest=sha(p/"PARTS.sha256"))


def run(staging, dest):
    if not __debug__:
        raise RuntimeError("Assertions required")
    dest.mkdir(parents=True, exist_ok=True)
    assert not dest.resolve().is_relative_to(here.parents[3])
    odd = json.loads((here.parent/"local-joins/odd83.json").read_text())
    cases = json.loads((terminal/"cases.json").read_text())
    reports = {}
    for key in [*codes, "42242"]:
        parent = cases["odd4_delivery"+key[:-1]]
        path = terminal/parent["file"]
        assert sha(path) == parent["sha256"]
        source = path.read_text(encoding="utf8")
        body = source.split("def H"+key[-1]+" : Prop :=\n")[1]
        body = re.split(r"\n(?:def H|set_option|theorem main)", body)[0].strip()
        assert len(body) <= 2000
        child = dest/key
        child.mkdir(exist_ok=True)
        target = child/"target.lean"
        ns = source.split("\nnamespace ")[1].splitlines()[0]
        target.write_bytes(("import Mathlib\ndef "+ns+".H"+key[-1]+" : Prop :=\n"+body+"\n").encode())
        reports[key] = dict(parent=parent["sha256"], target=sha(target), chars=len(body))
        if key == "42242":
            assert str(odd["matched_sets"]+odd["pending422"]).replace(" ", "") in body
            continue
        code = codes[key]
        j = list(codes).index(key)
        ports = odd["pending422"][j]
        p = staging/("Q7-"+code)
        assert sha(p/"p.lrat") == pins[j]
        for line in (p/"SOURCE.sha256").read_text().splitlines():
            h, name = line.split()
            assert sha(p/name) == h, name
        assert str(ports).replace(" ", "") in body
        assert "ports="+str(ports) in (p/"masks.py").read_text()
        assert "x ∈ u ↔ x ∈ "+str(ports) in (p/f"Rows{code}.lean").read_text(encoding="utf8")
        link = subprocess.check_output([sys.executable, "-B", "-X", "utf8", "link.py"], cwd=p)
        assert link.replace(b"\r\n", b"\n") == (p/f"Z{code}Link.lean").read_bytes()
        roots = [int(r.split()[1]) for r in (p/"root_ids").read_text().splitlines()]
        lean = (p/f"Z{code}Roots.lean").read_text(encoding="utf8")
        assert roots == list(map(int, re.findall(r"Valid f (\d+)", lean)))
        reports[key].update(code=code, ports=ports, link=sha(p/f"Z{code}Link.lean"),
                            **blocks(p, child))
        print(key, reports[key], flush=True)
    (dest/"four.json").write_bytes((json.dumps(reports, indent=2)+"\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("staging", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    run(args.staging.resolve(), args.dest.resolve())
