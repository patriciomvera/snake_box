"""Factor the archived dependency closures by exact consumer sets."""
import json,sys,hashlib
from pathlib import Path
import numpy as np

here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
assert __debug__ and sys.byteorder=="little" and not out.is_relative_to(here.parents[3])
def sha(f):
    with f.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def factor(g,counts):
    d=out/g/"dag"
    tail=json.loads((out/"guard433"/(g+".json")).read_bytes())
    assert sha(here.parents[2]/"q7-terminal"/tail["file"])==tail["sha256"]
    assert sha(d/"groups")==counts["sha256"]
    t=np.memmap(d/"groups",dtype="u1",mode="r")
    a,b,k=[np.memmap(d/name,dtype="<u4",mode="r") for name in ("left","right","pivot")]
    base=4168 if g.startswith("4") else json.loads((d/"meta.json").read_bytes())["base"]
    assert len(a)==len(b)==len(k)==len(t)
    full=(1<<len(tail["derived"]))-1
    exports=np.zeros(len(t),dtype="u1")
    for j,ids in enumerate(tail["derived"]):
        exports[ids]|=1<<j
    for p in (a,b):
        for start in range(base,len(t),200000):
            ids=np.flatnonzero(t[start:start+200000])+start
            q=p[ids]
            assert np.all((q>0)&(q<ids)&(k[ids]>0)&((t[q]&t[ids])==t[ids]))
            cross=t[q]!=t[ids]
            np.bitwise_or.at(exports,q[cross],t[ids[cross]])
    sizes=np.bincount(t[base:],minlength=full+1)
    assert sizes[full]==counts["shared"] and sum(sizes[1:])==counts["union"]
    blocks={}
    for tag in range(full,0,-1):
        if not sizes[tag]: continue
        ids=np.flatnonzero((t==tag)&(exports>0))
        ids=ids[ids>=base]
        blocks[tag]=[int(sizes[tag]),len(ids)]
    shared=set(map(int,np.flatnonzero((t==full)&(exports>0))))
    residual=list(map(int,np.flatnonzero((t[base:]>0)&(t[base:]!=full))+base))
    goals=sum(tail["derived"],[])
    required=set(goals)|{int(p[i]) for p in (a,b) for i in residual}
    sources=sorted(required-set(residual))
    assert shared==set(sources) and all(t[i]==full for i in sources)
    need=required|set(residual)
    masks={}
    pins=set()
    if g.startswith("4"):
        info=json.loads((here/"four.json").read_bytes())[g]
        manifest=out.parent/("Q7-"+info["code"])/"PARTS.sha256"
        assert sha(manifest)==info["manifest"]
        todo=set(residual)
        for row in reversed(manifest.read_text().splitlines()):
            h,name=row.split()
            part=out/g/name
            assert sha(part)==h
            for line in part.read_bytes().splitlines():
                i=int(line.partition(b" ")[0])
                if i in need:
                    _,m,*r=map(int,line.split())
                    assert masks.setdefault(i,m)==m
                    if r and i in todo:
                        assert r[:3]==[a[i],b[i],k[i]]
                        todo.remove(i)
            if not todo and masks.keys()==need: break
        assert not todo
    else:
        assert sha(d/"meta.json")==tail["dag"]
        meta=json.loads((d/"meta.json").read_bytes())
        for name in ("masks","left","right","pivot"):
            assert sha(d/name)==meta["sha256"][name]
        w=meta["width"]
        pins=set(meta["pins"])
        with (d/"masks").open("rb") as f:
            for i in sorted(need):
                f.seek(w*i)
                masks[i]=int.from_bytes(f.read(w),"little")
    def lits(i):
        m=masks[i]
        while m:
            u=m&-m
            m-=u
            j=u.bit_length()-1
            if j//2 in pins:
                assert j%2
            else:
                yield (-1 if j%2 else 1)*(j//2)
    L={i:list(lits(i)) for i in need}
    def typ(i):
        return "("+" → ".join([("¬" if v>0 else "")+"f "+str(abs(v)) for v in L[i]]+["False"])+")"
    original=(here.parents[2]/"q7-terminal"/tail["file"]).read_text(encoding="utf8")
    for j,ids in enumerate(tail["derived"],1):
        assert original.split(f"def H{j} : Prop :=\n")[1].split("\ndef H")[0].split("\ntheorem main")[0].rstrip().endswith(" ∧ ".join(map(typ,ids)))
    ids={v:"p"+str(j) for j,v in enumerate(sources+residual)}
    name="Join"+g
    lines=["import Std","theorem "+name+" (f : Nat → Prop)"]
    lines.extend(f"    ({ids[i]} : {typ(i)})" for i in sources)
    lines.append("    : "+" ∧ ".join(map(typ,goals))+" := by")
    for i in residual:
        x,y,v=map(int,(a[i],b[i],k[i]))
        bit=1<<(2*v)
        assert masks[x]&bit and masks[y]&(2*bit) and v not in pins
        assert masks[i]==((masks[x]^bit)|(masks[y]^(2*bit)))
        args={lit:chr(97+j) if j<25 and j!=5 else "u"+str(j) for j,lit in enumerate(L[i])}
        def use(q,var,val):
            return ids[q]+" "+" ".join(val if lit==var else args[lit] for lit in L[q])
        proof=use(x,v,"(fun z => "+use(y,-v,"z")+")")
        fn="fun "+" ".join(args.values())+" => " if args else ""
        lines.append(f"  have {ids[i]} := "+fn+proof)
    lines+=["  exact ⟨"+", ".join(ids[i] for i in goals)+"⟩","#print axioms "+name]
    path=out/(name+".lean")
    path.write_bytes(("\n".join(lines)+"\n").encode())
    result=dict(shared=counts["shared"],roots=sum(i<base for i in sources),shared_exports=sum(i>=base for i in sources),derived=len(residual),goals=len(goals),
                steps_avoided=sum(counts["steps"])-counts["union"],bytes=path.stat().st_size,sha256=sha(path),
                blocks=blocks)
    print(g,result,flush=True)
    return result

report={g:factor(g,c) for g,c in json.loads((here/"dependency-counts.json").read_bytes()).items()}
(out/"joins.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
