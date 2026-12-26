"""Audit shared predecessors for the exact 23 goals. Keep the arrays in private scratch."""
from pathlib import Path
from array import array
import json,sys
from trace import sha

here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
assert __debug__ and sys.byteorder=="little" and not out.is_relative_to(here.parents[3])
def audit(g):
    tail=json.loads((out/"guard433"/(g+".json")).read_text())
    assert sha(here.parents[2]/"q7-terminal"/tail["file"])==tail["sha256"]
    d=out/g/"dag"
    if g.startswith("R"):
        assert sha(d/"meta.json")==tail["dag"]
        meta=json.loads((d/"meta.json").read_text())
        base,n=meta["base"],meta["n"]
        def load(name):
            r=array("I")
            assert sha(d/name)==meta["sha256"][name]
            with (d/name).open("rb") as f:
                r.fromfile(f,n)
            return r
        a,b,k=map(load,("left","right","pivot"))
    else:
        info=json.loads((here/"four.json").read_text())[g]
        manifest=out.parent/("Q7-"+info["code"])/"PARTS.sha256"
        assert sha(manifest)==info["manifest"]
        base,n=4168,info["goal"]+1
        a,b,k=(array("I",[0])*n for _ in range(3))
        d.mkdir(exist_ok=True)
        for row in manifest.read_text().splitlines():
            h,name=row.split()
            part=out/g/name
            assert sha(part)==h
            with part.open("rb") as f:
                for line in f:
                    r=line.split()
                    if len(r)==2:
                        continue
                    i=int(r[0])
                    assert not a[i] and len(r)==6
                    a[i],b[i],k[i]=map(int,r[2:5])
                    assert 0<a[i]<i and 0<b[i]<i
        for name,arr in zip(("left","right","pivot"),(a,b,k)):
            with (d/name).open("wb") as f:
                arr.tofile(f)
    tags=bytearray(n)
    for j,ids in enumerate(tail["derived"]):
        for i in ids:
            assert base<=i<n and not tags[i]
            tags[i]=1<<j
    for i in reversed(range(base,n)):
        if tags[i]:
            assert 0<a[i]<i and 0<b[i]<i and k[i]
            tags[a[i]]|=tags[i]
            tags[b[i]]|=tags[i]
    (d/"groups").write_bytes(tags)
    def counts(v):
        return [sum(v.count(x) for x in range(1,16) if x&(1<<j)) for j in range(len(tail["derived"]))]
    result=dict(roots=counts(tags[:base]),steps=counts(tags[base:]),shared=tags[base:].count((1<<len(tail["derived"]))-1),
                union=n-base-tags[base:].count(0),sha256=sha(d/"groups"))
    print(g,result,flush=True)
    return result

report={g:audit(g) for g in ("R7","R21","4221","4222","4223","42241")}
(out/"dependency-counts.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
