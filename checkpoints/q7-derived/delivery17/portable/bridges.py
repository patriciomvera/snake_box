"""Assemble the four exact conditional bridges in a private scratch directory."""
import json
from pathlib import Path
import sys
from four import codes, terminal, sha

staging, dest = (Path(x).resolve() for x in sys.argv[1:])
cases = json.loads((terminal/"cases.json").read_text())
leaf = cases["odd4_delivery421113442"]
path = terminal/leaf["file"]
assert sha(path) == "193f4941261fbe4c85799e8590a08d5ac6458180961c4598a870ccd601ec5ec4"
template = path.read_text(encoding="utf8").splitlines(keepends=True)
reports = json.loads((dest/"four.json").read_text())
for key, code in codes.items():
    p = staging/("Q7-"+code)
    report = reports[key]
    target = dest/key/"target.lean"
    assert sha(target) == report["target"]
    header = target.read_text(encoding="utf8")
    name = header.split("def ")[1].split(" : Prop")[0]
    def source(kind):
        s = (p/f"Z{code}{kind}.lean").read_text(encoding="utf8")
        return "".join(line for line in s.splitlines(keepends=True)
                       if not line.startswith(("import ", "#print ")))
    def section(start, stop):
        return "".join(template[start:stop]).replace("012447", code).replace(
            "[0, 34, 36, 56]", str(report["ports"]))
    body = (source("Geometry")+section(148,429)+source("Logic")+source("Roots")+
            source("Rules")+section(812,1127)+source("Model").replace(
                "open SnakeCut SnakeOneCrossing SnakePairPacking ", "open ")+
            source("Link")+section(1449,1491))
    assert "012447" not in body and "34, 36, 56" not in body
    bridge = f"""
open Q7.Orbit{code}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge{code} (refutes : ∀ f, Cert{code}.Roots f → False) : {name} := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  exact refutes (assign z) (Cert{code}.linkRoots (h.model cut))
#print axioms bridge{code}
"""
    (dest/key/"Bridge.lean").write_bytes((header.replace("import Mathlib", "import Std")+body+bridge).encode())
