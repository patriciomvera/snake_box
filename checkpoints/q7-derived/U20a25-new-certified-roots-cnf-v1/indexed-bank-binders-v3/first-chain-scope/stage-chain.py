#!/usr/bin/env python3
"""Stage exact scoped public U20a25 proof sources; no execution."""
import pathlib,hashlib,json,subprocess,sys
scope,pkg,source,ancestors,tools,bank=map(pathlib.Path,sys.argv[1:])
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(scope.read_bytes())=="720d1fb052754011b45f9d84b4ed41de4b3633805c1d51ff62040281feda7d41"
m=json.loads(scope.read_bytes())
assert m["checker"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
keys=["mid01", "mid02", "mid03", "mid04", "mid05", "mid06", "mid07", "first_transition_v2"]
assert m["selector"]==keys and list(m["cases"])==keys
repos={"source":source,"ancestors":ancestors,"tools":tools,"bank":bank}
refs={"source":"daa5af58212674ae4d461c17c874349f57b1a6cd","ancestors":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","tools":"1bad48cf51f521b85ebc401a9e80a0de29611089","bank":"c8f11bf3bba9d8bd74d5fe8d652b6f8c72f84b7d"}
for k,r in repos.items():
    assert subprocess.check_output(["git","-C",str(r),"rev-parse","HEAD"],text=True).strip()==refs[k]
    assert not subprocess.check_output(["git","-C",str(r),"status","--porcelain"],text=True).strip()
pkg.mkdir(exist_ok=False)
for local,pin in m["pins"].items():
    r=repos[pin["checkout"]];assert refs[pin["checkout"]]==pin["ref"]
    p=r/pin["path"];data=p.read_bytes()
    assert H(data)==pin["sha"] and len(data)==pin["bytes"],local
    blob=subprocess.check_output(["git","-C",str(r),"hash-object",str(p.resolve())],text=True).strip()
    actual=subprocess.check_output(["git","-C",str(r),"rev-parse",pin["ref"]+":"+pin["path"]],text=True).strip()
    assert blob==actual and blob==pin.get("blob",actual),local
    dst=pkg/local;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
for i,k in enumerate(keys):
    c=m["cases"][k]
    assert c["requires"]==([keys[i-1]] if i else [])
    assert len(c["inputs"])==i+6 and c["file"] not in c["inputs"]
    assert H((pkg/c["file"]).read_bytes())==c["sha256"]
    assert all((pkg/p).is_file() for p in c["inputs"])
    print("EXACT_GATE",k,c["target"],c["sha256"],*[(p,m["pins"][p]["sha"]) for p in c["inputs"]])
vv=json.loads((pkg/"ROOT-ACTUAL-VERDICT.json").read_bytes());ll=json.loads((pkg/"ROOT-ACTUAL-LINEAGE.json").read_bytes());aa=json.loads((pkg/"ROOT-ACTUAL-AUDIT.json").read_bytes())
assert vv["ok"] and vv["verdict"]=="accepted" and "OMA guard: ok" in vv["log"]
assert ll["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519" and ll["sha256"]==aa["sourceSHA"]==m["rootActual"]["sourceSHA"]
assert H((pkg/"ROOT-ACTUAL-VERDICT.json").read_bytes())==aa["verdictSHA"]==m["rootActual"]["verdictSHA"]
(pkg/"cases.json").write_text(json.dumps(m["cases"],indent=2)+"\n")
(pkg/"PILOT-SCOPE.json").write_bytes(scope.read_bytes())
files=[*m["pins"],"cases.json","PILOT-SCOPE.json"]
(pkg/"SHA256SUMS").write_text("".join(H((pkg/p).read_bytes())+"  "+p+"\n" for p in sorted(files)))
print("EXACT_STAGE",len(m["pins"]),"source/tool files",len(keys),"candidate scopes")
