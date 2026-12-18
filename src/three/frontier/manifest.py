"""Build the checksum inventory for the current public Lean layer."""
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
modules = (here / "modules").read_text().splitlines()
if len(modules) != len(set(modules)):
    raise ValueError("repeated module")
paths = ["AuditRoll.lean", "expected.txt", "dependencies.sha256", "modules",
         "ledger.tsv", "pending.txt", "donors.tsv", "ready.txt", "awaiting-donors.tsv"]
for module in modules:
    if not re.fullmatch("[A-Za-z0-9_]+", module):
        raise ValueError(module)
    file = module + ".lean"
    paths.append(file if (here / file).is_file() else "../roll281/" + file)
for path in sorted(paths):
    print(sha256((here / path).read_bytes()).hexdigest(), path, sep="  ")
