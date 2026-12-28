#!/usr/bin/env python3
"""Stage exact scoped public U20a19 proof sources; no execution."""
import pathlib,hashlib,json,subprocess,sys
scope,pkg,source,ancestors,tools,u19,chrono,complement,inherited=map(pathlib.Path,sys.argv[1:])
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(scope.read_bytes())=="8ba8d88203eb1ffa0947dd01767adc128e965ca5cfd0c9b2e51150ad937d0b6c"
m=json.loads(scope.read_bytes())
assert m["checker"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
keys=["u19_inherited_range_1","u19_inherited_range_2","u19_inherited_range_3","u19_inherited_range_4"]
assert m["selector"]==keys and list(m["cases"])==keys
repos={"source":source,"ancestors":ancestors,"tools":tools,"u19":u19,"chrono":chrono,"complement":complement,"inherited":inherited}
refs={"source":"daa5af58212674ae4d461c17c874349f57b1a6cd","ancestors":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","tools":"1bad48cf51f521b85ebc401a9e80a0de29611089","u19":"b7acf46af04b156b7e76ed0efde541eedaad9105","chrono":"b18fa0d9774b145a1c0e8377a8c3d0808d656cbc","complement":"a9318e1e139f0236b2fe450b32d60b7e3d453336","inherited":"c3bf2e2d8782cb6efa6db7ec99cdadb2d95958d0"}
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
    assert c["requires"]==[]
    assert len(c["inputs"])==16 and c["file"] not in c["inputs"]
    assert H((pkg/c["file"]).read_bytes())==c["sha256"]
    assert all((pkg/p).is_file() for p in c["inputs"])
    print("EXACT_GATE",k,c["target"],c["sha256"],*[(p,m["pins"][p]["sha"]) for p in c["inputs"]])
(pkg/"cases.json").write_text(json.dumps(m["cases"],indent=2)+"\n")
(pkg/"PILOT-SCOPE.json").write_bytes(scope.read_bytes())
files=[*m["pins"],"cases.json","PILOT-SCOPE.json"]
(pkg/"SHA256SUMS").write_text("".join(H((pkg/p).read_bytes())+"  "+p+"\n" for p in sorted(files)))
print("EXACT_STAGE",len(m["pins"]),"source/tool files",len(keys),"candidate scopes")
