"""Produce candidate certificates. Lean checks their consequences independently."""
from itertools import combinations
from pathlib import Path
import re

def adjacent(i, j):
    return (i ^ j).bit_count() == 1

def star_masks(m):
    occupied = [v for v in range(64) if (m >> v) & 1]
    ends = [v for v in occupied if sum(adjacent(v, w) for w in occupied) <= 1]
    for triple in combinations(ends, 3):
        far = [i for i in range(64) if i not in occupied and
               all(not adjacent(i, j) for j in triple)]
        for color in (0, 1):
            forced = [v for v in far if v.bit_count() % 2 == color]
            if len(forced) != 9:
                continue
            stars = []
            for v in far:
                near = [w for w in forced if adjacent(v, w)]
                if len(near) >= 3:
                    stars.append((v, *near[:3]))
            if len(far) - len(stars) < 19:
                yield (m, *triple, stars[:len(far)-18])

if __name__ == '__main__':
    src = Path(__file__).parent / 'checked'
    masks = re.findall(r'\d{12,}', (src/'MaskCheck.lean').read_text().split('theorem')[0])
    # Six literal candidates from Near25P09Inventory. No completeness assumption.
    masks.extend([13917613168373575819, 13935032405212844171, 13953641827953586315,
                  14096562001510969483, 14096562001510977675, 16223456040148316299])
    for m in masks:
        for row in star_masks(int(m)):
            print(row)
