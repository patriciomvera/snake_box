"""Register the guarded coverage step in a dedicated terminal checkout, without dispatching."""
import hashlib
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
key="odd4_delivery42242"
digest="44186fc247de7d955e68a0a1fb5db88ee3195e9b0153602542267a138c474361"
def sha(b):
    return hashlib.sha256(b).hexdigest()

def stage(root):
    assert __debug__
    spec=root/"cases.json"
    cases=json.loads(spec.read_bytes())
    parent=cases["odd4_delivery4224"]
    assert sha((root/parent["file"]).read_bytes())==parent["sha256"]
    target=parent["target"]+".R1.H2"
    rel="proofs/"+target+".lean"
    b=(here/"Coverage42242.lean").read_bytes()
    assert sha(b)==digest
    assert b.startswith(("import OMAReductions.R_"+parent["target"].replace(".","_")+"_R1\n").encode())
    assert ("theorem OMA.solution : OMA.R_"+parent["target"].replace(".","_")+"_R1.H2 := by").encode() in b
    entry=dict(target=target,file=rel,sha256=digest,inputs=parent["inputs"]+[parent["file"]],subgoals=0)
    assert key not in cases or cases[key]==entry
    assert not (root/rel).exists() or (root/rel).read_bytes()==b
    assert not (root/"reductions"/(target+".R1.lean")).exists()
    ledger=root/"SHA256SUMS"
    candidates=root/"candidates.sha256"
    def rows(file):
        return {name:h for h,name in (line.split("  ",1) for line in file.read_text().splitlines())}
    manifest=rows(ledger)
    sources=rows(candidates)
    for name in entry["inputs"]:
        assert sha((root/name).read_bytes())==manifest[name]
    for table in (manifest,sources):
        assert rel not in table or table[rel]==digest
    cases[key]=entry
    payload=(json.dumps(cases,indent=2)+"\n").encode()
    listing=candidates.read_bytes()
    if rel not in sources:
        listing+=(digest+"  "+rel+"\n").encode()
    manifest.update({rel:digest,"cases.json":sha(payload),"candidates.sha256":sha(listing)})
    (root/rel).write_bytes(b)
    spec.write_bytes(payload)
    candidates.write_bytes(listing)
    ledger.write_bytes("".join(manifest[n]+"  "+n+"\n" for n in sorted(manifest)).encode())
    for name in (rel,"cases.json","candidates.sha256"):
        assert sha((root/name).read_bytes())==rows(ledger)[name]
    print(key,digest,rel)

if __name__=="__main__":
    stage(Path(sys.argv[1]).resolve())
