"""Derive canonical orientations from the verified list printed by PrintBank."""
from pathlib import Path

root = Path(__file__).resolve().parent
bank = list(map(int, (root / "bank.txt").read_text().split()))
seen = set(bank)
rows = []
manifest = ["rank\tmask\tdonor\tproof"]


def path_from(points, start):
    path = [start]
    for x in path:
        path.extend(y for y in points if (x ^ y).bit_count() == 1 and y not in path)
    return path


extra = list(map(int, (root / "additional.txt").read_text().split()))
for mask in bank + extra:
    if mask not in bank:
        assert mask not in seen
        seen.add(mask)
    pts = [i for i in range(64) if mask >> i & 1]
    path = path_from(pts, 0)
    other = set(pts) - set(path)
    rank = len(other) - 1
    assert len(path) > len(other)
    proof = "C3Stem.bank_closed" if mask in bank else "C3Affine.additional"
    manifest.append(f"{rank}\t{mask}\t{mask}\t{proof}")
    axes = []
    for a, b in zip(path, path[1:]):
        j = (a ^ b).bit_length() - 1
        if j not in axes:
            axes.append(j)
    assert axes == list(range(len(axes)))
    axes = []
    for a, b in zip(path[::-1], path[-2::-1]):
        j = (a ^ b).bit_length() - 1
        if j not in axes:
            axes.append(j)
    assert len(axes) >= 5
    axes.extend(i for i in range(6) if i not in axes)
    new = sum(1 << sum((((v ^ path[-1]) >> j) & 1) << i for i, j in enumerate(axes)) for v in pts)
    if new in seen:
        continue
    seen.add(new)
    swaps = []
    for i in range(6):
        j = axes.index(i)
        if j != i:
            swaps.append((i, j))
            axes[i], axes[j] = axes[j], axes[i]
    rows.append(f"  ({new}, {mask}, {path[-1]}, {swaps})")
    manifest.append(f"{rank}\t{new}\t{mask}\tC3Affine.transferred")
expected = "\n".join(manifest) + "\n"
assert (root / "coverage.tsv").read_text() == expected
assert ",\n".join(rows) in (root / "checked/Images.lean").read_text()
print(f"{len(bank)} saved, {len(extra)} additional, {len(rows)} affine transfers")
