"""Bind Check103 to its actual children and check the two nested reductions together."""
from pathlib import Path
import sys
from four import here, codes

dest = Path(sys.argv[1]).resolve()
check = (here.parent/"boundaries-six/Check103.lean").read_text(encoding="utf8")
source = "import Std\n"+check[check.index("def OMA."):]
source = source.replace("split_ifs at *", "(repeat' first | split at h | split)")
root = source.split("def ")[1].split(" : Prop")[0]
first, second = [s.splitlines()[0] for s in source.split("\nnamespace ")[1:]]
for k in [*codes, "42242"]:
    child = (dest/k/"target.lean").read_text(encoding="utf8")
    name, body = child.split("def ")[1].split(" : Prop :=\n")
    assert name == (first if len(k)==4 else second)+".H"+k[-1]
    assert "def H"+k[-1]+" : Prop :=\n"+body in source
source += f"""
theorem join422
    (a : {first}.H1)
    (b : {first}.H2)
    (c : {first}.H3)
    (d : {second}.H1)
    (cover : {second}.H2) : {root} :=
  {first}.main a b c ({second}.main d cover)

#print axioms join422
"""
(dest/"Join.lean").write_bytes(source.encode())
