"""Recover exact boundary predicates. Fragments are for a fixed assignment, not separate reductions."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile
from trace import graph, sha

here = Path(__file__).resolve().parent
bank = here.parent/"boundaries-six"
prefix = "fun (f : Nat → Bool) => ∀ w ∈ (["
suffix = ("] : List Nat), ∃ j : Nat, let k := (w >>> (13*j)) % 8192; "
          "k ≠ 0 ∧ f (k / 2) = (k % 2 == 0)")


def encode(m):
    orig, w, j = m, 0, 0
    while m:
        b = m & -m
        k = b.bit_length()-1
        assert 1 < k < 8192
        w |= k << (13*j)
        m -= b
        j += 1
    decoded, v = 0, w
    while v:
        decoded |= 1 << (v % 8192)
        v >>= 13
    assert decoded == orig
    return str(w)


def fragments(words):
    group, size = [], len(prefix)+len(suffix)
    for word in words:
        if size+len(word)+bool(group) > 2000:
            assert group
            yield prefix+",".join(group)+suffix
            group, size = [], len(prefix)+len(suffix)
        size += len(word)+bool(group)
        group.append(word)
    if group:
        yield prefix+",".join(group)+suffix


def run(group, staging, dest):
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert not dest.is_relative_to(here.parents[3])
    dest.mkdir(parents=True, exist_ok=True)
    for line in (bank/"SHA256SUMS").read_text().splitlines():
        h, name = line.split()
        assert sha(bank/name) == h
    z = staging/(group+"-inputs.zip")
    if z.exists():
        assert sha(z) == json.loads((bank/"Six57.json").read_text())["inputs"][z.name]
        p = dest/"inputs"
        with zipfile.ZipFile(z) as f:
            for name in ("p.cnf", "p.lrat", "trim.log", "root_ids"):
                f.extract(name, p)
    elif group == "R7":
        import re
        import shutil
        archive = staging/"R7-restored"
        bridge = staging/"ExactBridges"
        p = dest/"inputs"
        p.mkdir(exist_ok=True)
        assert sha(staging/"Q7-six-R7-regenerated-LRAT.tar.zst") == "7c19817a9efadbf8e1c6feee727033d43b2e63adf6768db5a6d337880d118f15"
        assert sha(staging/"Q7R7LratCheck.log") == "444d21f5222e59fb6068d255083264deef09e38c6b4043e36060090cd93196c4"
        assert sha(archive/"SHA256SUMS") == "042dfdf0405780812d7081b14bbe6da1105d1b0ba446b5f376f9b61f766e908e"
        for line in (archive/"SHA256SUMS").read_text().splitlines():
            h, name = line.split()
            assert sha(archive/name) == h
        files = {"p.cnf": archive/"exactR7.cnf", "p.lrat": archive/"exactR7.lrat",
                 "root_ids": bridge/"R7/root_ids", "trim.log": bridge/"R7/trim.log"}
        pins = {name: h for h, name in (line.split() for line in
                (bridge/"R7/hashes").read_text().splitlines())}
        assert pins == {"p.cnf": "b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5",
                        "p.lrat": "ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c"}
        assert sha(staging/"SixRules/exactR7.cnf") == pins["p.cnf"]
        pins.update(root_ids="0ad3b0bb0c53d954384104e5a48724936c4fbeabe170ab6dd4a7f1d98a3e9479",
                    **{"trim.log": "cc9795628adabebdc2fb5cdf5408c7217789d24a116af8f37b44b83f09a20dad"})
        for name, src in files.items():
            assert sha(src) == pins[name]
            shutil.copyfile(src, p/name)
            assert sha(p/name) == pins[name]
        assert sha(bridge/"R7Roots.lean") == "9458f7e0eaeed6c96b563237d5bc83a5de6915b289f98c2d77773f0701f095f1"
        assert sha(bridge/"R7Bridge.lean") == "34244652eb0c0a7bddd1ead3767aa81c0c8d48809982bd9c2e3f446f15c36e11"
        assert sha(bridge/"R7Bridge.log") == "95c2df91b767830f41040a88600fa1738e3e8e3db7836bb840c885f4b0622fd2"
        ordered = [line.split()[1] for line in (p/"root_ids").read_text().splitlines()]
        assert len(ordered) == json.loads((bank/"Six57.json").read_text())["coverage"]["R7"]["rows"]
        assert ordered == re.findall(r"Valid f (\d+)", (bridge/"R7Roots.lean").read_text(encoding="utf8"))
    else:
        assert group == "R21"
        p = staging/"R21-inputs"
        assert sha(p/"p.cnf") == "9acab414dc84257b2dd05387e2055fff0763e8468bb1d0f16657e0961ac68a62"
        assert sha(p/"p.lrat") == "c8ae80fd718fab5a4f491f61fc8ea2fa4bf3caf7804e58d61001a7242488c91a"
    report = json.loads((bank/(group+".boundary.json")).read_text())
    base, masks, A, B, K, vis, goal, roots = graph(p, dest)
    ports = [0, 12, 48, int(group[1:])]
    bits = {offset+x: 1 for x in ports for offset in (1, 65, 193)}
    nodes = range(len(base), len(A))
    for i in nodes:
        if not vis[i]:
            continue
        a, b, k = A[i], B[i], K[i]
        if k in bits:
            r = b
        elif not (masks[a] >> (2*k) & 1):
            r = a
        elif not (masks[b] >> (2*k+1) & 1):
            r = b
        else:
            masks[i] = (masks[a] ^ (1 << (2*k))) | (masks[b] ^ (2 << (2*k)))
            continue
        masks[i], A[i], B[i] = masks[r], r, 0
    assert not masks[goal] & ~sum(1 << (2*k+1) for k in bits)
    active = bytearray(len(A))
    active[goal] = 1
    last = array_zeros(len(A))
    for i in reversed(nodes):
        if active[i]:
            for x in A[i], B[i]:
                if x:
                    active[x] = 1
                    if not last[x]:
                        last[x] = i
    live, step, count, largest = set(), 0, 0, 0
    index = []
    for i in nodes:
        if not active[i]:
            continue
        for x in A[i], B[i]:
            if x and last[x] == i:
                live.discard(x)
        live.add(i)
        if not B[i]:
            continue
        step += 1
        if step != 512 and step % 24576:
            continue
        words = [encode(masks[x]) for x in sorted(live)]
        s = "["+",".join(words)+"]"
        assert report["frontiers"][len(index)] == dict(
            step=step, clauses=len(words), characters=len(s),
            sha256=hashlib.sha256(s.encode()).hexdigest())
        parts = list(fragments(words))
        assert [w for part in parts for w in part[len(prefix):-len(suffix)].split(",")] == words
        largest = max(largest, max(map(len, parts)))
        assert largest <= 2000
        count += len(parts)
        data = dest/f"{step}.txt"
        data.write_bytes(("\n".join(parts)+"\n").encode())
        index.append(dict(step=step, chunks=len(parts), sha256=sha(data)))
        if len(index) % 40 == 1:
            print(step, len(parts), flush=True)
    masks.close()
    assert step == report["resolutions"] and len(index) == len(report["frontiers"])
    stats = dict(port=group, resolutions=step, frontiers=len(index), fragments=count,
                 max_chars=largest, roots=len(roots), goal=goal)
    print(stats)
    (dest/"index.json").write_bytes((json.dumps(index, indent=2)+"\n").encode())
    stats["index_sha256"] = sha(dest/"index.json")
    (dest/"stats.json").write_bytes((json.dumps(stats, indent=2)+"\n").encode())


def array_zeros(n):
    from array import array
    return array("I", [0])*n


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("group", choices=["R7", "R21"])
    parser.add_argument("staging", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    run(args.group, args.staging.resolve(), args.dest.resolve())
