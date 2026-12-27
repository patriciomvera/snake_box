"""Validate the public raw root source order against private reconstructed roots."""
from pathlib import Path
from graph_io import G,sha
import sys,re
repo=Path(sys.argv[1])
expected={"R7":"9458f7e0eaeed6c96b563237d5bc83a5de6915b289f98c2d77773f0701f095f1",
          "R21":"19f6f2187f4064ec6cb5f510424fde045939ab5fab5d1d74a65b03cbec696261"}
for group,h in expected.items():
    g=G(group)
    p=repo/"src"/"six"/"ExactBridges"/(group+"Roots.lean")
    assert sha(p)==h
    words=re.findall(r"Valid f (\d+)",p.read_text())
    assert list(map(int,words))==list(g.roots.values())
    print(group,len(words),"exact ordered roots",h)
