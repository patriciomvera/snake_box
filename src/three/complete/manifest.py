"""Build the checksum inventory for the current public Lean layer."""
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
modules = (here / "modules").read_text().splitlines()
if len(modules) != len(set(modules)):
    raise ValueError("repeated module")
paths = ["Complete348.lean", "ThreeClosed.lean", "AuditThree.lean", "three-expected.txt", "verify.sh", "AuditRoll.lean", "expected.txt", "dependencies.sha256", "modules",
         "ledger.tsv", "pending.txt", "donors.tsv", "ready.txt", "awaiting-donors.tsv"]
for module in modules:
    if not re.fullmatch("[A-Za-z0-9_]+", module):
        raise ValueError(module)
    file = module + ".lean"
    paths.append(next(d + file for d in ["", "../roll344/", "../roll336/", "../roll326/", "../frontier/", "../after318/", "../roll281/"]
                      if (here / d / file).is_file()))
for path in sorted(paths):
    print(sha256((here / path).read_bytes()).hexdigest(), path, sep="  ")
