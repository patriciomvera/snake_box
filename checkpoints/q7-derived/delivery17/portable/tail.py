"""Package a terminal dependency cone using only exact signed literals of the archived model."""
import json
import mmap
import os
import subprocess
import sys
from pathlib import Path
from trace import sha

here=Path(__file__).resolve().parent
terminal=here.parents[2]/"q7-terminal"
oma,out=(Path(s).resolve() for s in sys.argv[1:3])
guard=out/"guard433"
os.environ.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1", LEAN_PATH=str(guard),
                  OMA_LINT_BASE=(terminal/"oma-main.txt").read_text().strip(),
                  OMA_LINT_MERGED="1",PYTHONUTF8="1")
assert __debug__ and subprocess.check_output(["git","rev-parse","HEAD"],cwd=oma,text=True).strip()==os.environ["OMA_LINT_BASE"]
for row in (terminal/"oma-objects.txt").read_text().splitlines():
    blob,h,name=row.split()
    assert sha(oma/name)==h
parent=json.loads((terminal/"cases.json").read_text())["pair6_delivery0"]
assert sha(oma/parent["file"])==parent["sha256"]
parent_body=(oma/parent["file"]).read_text(encoding="utf8")
assert parent_body[parent_body.index("namespace OMA."):] in (guard/"Parent.lean").read_text(encoding="utf8")
assert "OMA guard: ok" in (guard/"Parent.log").read_text()

def build(group):
    odd=group.startswith("422")
    if odd:
        child=int(group[-1])
        cases=json.loads((terminal/"cases.json").read_text())
        par=cases["odd4_delivery"+group[:-1]]
        for path in par["inputs"]+[par["file"]]:
            assert sha(terminal/path)==sha(oma/"reductions"/Path(path).name)
        info=json.loads((here/"four.json").read_text())[group]
        assert sha(out/group/"target.lean")==info["target"]
        work=out/group
        manifest=out.parent/("Q7-"+info["code"])/"PARTS.sha256"
        assert sha(manifest)==info["manifest"]
        digest,part=manifest.read_text().splitlines()[-1].split()
        assert sha(work/part)==digest
        A,B,K,last,M={},{},{},{},{}
        for line in (work/part).read_text().splitlines():
            i,m,*r=map(int,line.split())
            M[i]=m
            if r:
                A[i],B[i],K[i],last[i]=r
                last[i]=1
        goal=info["goal"]
        base=4168
        pins=set()
        def mask(i):
            return M[i]
    else:
        child={"R7":2,"R21":3}[group]
        work=out/group/"dag"
        meta=json.loads((work/"meta.json").read_text())
        assert meta["group"]==group
        def data(name):
            assert sha(work/name)==meta["sha256"][name]
            with (work/name).open("rb") as f:
                return memoryview(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)).cast("B" if name=="masks" else "I")
        A,B,K,last,M=map(data,("left","right","pivot","last","masks"))
        width,base,goal=meta["width"],meta["base"],meta["goal"]
        pins=set(meta["pins"])
        def mask(i):
            return int.from_bytes(M[i*width:(i+1)*width],"little")
    def clause(i):
        m=mask(i)
        result=[]
        while m:
            x=m&-m
            j=x.bit_length()-1
            m-=x
            if j//2 in pins:
                assert j%2==1
            else:
                result.append((j//2)*(-1 if j%2 else 1))
        return result
    assert not clause(goal)
    if odd:
        target=par["target"]+".R1.H"+str(child)
        mod="R_"+target.rsplit(".",1)[0].replace(".","_")
        ns="OMA."+mod+"_H"+str(child)+"_R1"
        prop="OMA."+mod+".H"+str(child)
        original=(work/"target.lean").read_text(encoding="utf8").split(" : Prop :=\n")[1].strip()
        assert original.endswith("→ False") and original in (oma/par["file"]).read_text(encoding="utf8")
        model="""fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val"""
        prefix=original[:-5].rstrip()+"\n let f := "+model+"\n "
    else:
        target=parent["target"]+".R1.H"+str(child)
        mod="R_"+target.rsplit(".",1)[0].replace(".","_")
        ns="OMA."+mod+"_H"+str(child)+"_R1"
        prop="OMA."+mod+".H"+str(child)
        original=parent_body.split(f"def H{child} : Prop :=\n")[1].split("\ndef H")[0].split("\ntheorem main")[0].strip()
        assert original.startswith("¬ ∃ ")
        bind,witness=original[4:].split(", ",1)
        assert bind.endswith("List Nat)")
        # The low model slots depend only on occupancy, endpoints and double columns.
        model="""fun n : Nat => if n ≤ 128 then
      ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
     else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d"""
        prefix="∀ "+bind+", ("+witness+") →\n let f := "+model+"\n "
    def typ(i):
        return "("+" → ".join([("¬" if v>0 else "")+"f "+str(abs(v)) for v in clause(i)]+["False"])+")"
    def groupify(frontier):
        groups=[]
        for i in sorted(frontier,key=lambda x:(-len(typ(x)),x)):
            choices=[(len(t),j) for j,(ids,t) in enumerate(groups) if len(t)+3+len(typ(i))<=1990]
            if choices:
                j=max(choices)[1]
                groups[j][0].append(i)
                groups[j][1]+=" ∧ "+typ(i)
            else:
                groups.append([[i],prefix+typ(i)])
        return groups
    # Expand backward until a raw root, a slot beyond the projected model or the
    # four-hypothesis limit would be crossed. A stopped node stays a derived goal.
    live={goal}
    done=set()
    pending={goal}
    while pending:
        i=max(pending)
        pending.remove(i)
        if i not in live:
            continue
        if odd and i not in A:
            continue
        a,b,k=A[i],B[i],K[i]
        if min(a,b)<base or max(map(abs,clause(a)+clause(b)),default=0)>(192 if odd else 256):
            continue
        if not clause(a) or not clause(b):
            continue
        assert a<i and b<i and last[i] and k not in pins
        assert mask(a)&(1<<(2*k)) and mask(b)&(2<<(2*k))
        assert mask(i)==((mask(a)^(1<<(2*k))) | (mask(b)^(2<<(2*k))))
        candidate=(live-{i})|{a,b}
        if len(groupify(candidate))>4:
            continue
        live=candidate
        done.add(i)
        pending.update({a,b}-done)
    # An older parent reached again through a different branch is already proved.
    live-=done
    groups=groupify(live)
    assert 2<=len(groups)<=4 and all(i>=base for i in live)
    lines=["import OMAReductions."+mod,"import Mathlib","namespace "+ns]
    hs=[]
    for j,(ids,t) in enumerate(groups,1):
        hs.append("H"+str(j))
        lines.append("def H"+str(j)+" : Prop :=\n"+t)
    lines+=["theorem main : "+" → ".join(hs+[prop])+" := by",
            "  intro "+" ".join("g"+str(j) for j in range(len(groups)))+" ex",
            "  obtain ⟨z,w,d,h⟩ := ex","  let f := "+model.replace("\n","\n  ")]
    use="z w d h"
    if odd:
        use="z inj adj a b c d e len hb hc hd sh he"
        lines[-3]="  intro "+" ".join("g"+str(j) for j in range(len(groups)))+" "+use
        lines.pop(-2)
    for j,(ids,t) in enumerate(groups):
        names=",".join("p"+str(i) for i in ids)
        lines.append("  obtain "+("⟨"+names+"⟩" if len(ids)>1 else names)+f" := g{j} {use}")
    for i in sorted(done):
        a,b,k=A[i],B[i],K[i]
        args={v:"u"+str(j) for j,v in enumerate(clause(i))}
        def apply(q,var,term):
            return "p"+str(q)+" "+" ".join(term if v==var else args[v] for v in clause(q))
        proof=apply(a,k,"(fun t => "+apply(b,-k,"t")+")")
        fn="fun "+" ".join(args.values())+" => " if args else ""
        lines.append("  have p"+str(i)+" : "+typ(i)+" := "+fn+proof)
    lines+=["  exact p"+str(goal),"end "+ns]
    candidate="\n".join(lines)+"\n"
    name="reductions/"+target+".R1.lean"
    dest=oma/name
    assert not dest.exists() or dest.read_bytes()==candidate.encode()
    dest.write_bytes(candidate.encode())
    r=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",name,"data/catalog.json"],
                     cwd=oma,capture_output=True,encoding="utf8")
    assert not r.stderr,r.stderr
    result=json.loads(r.stdout)
    print(group,len(done),len(live),list(map(len,result.get("hypotheses",[]))),result["errors"],flush=True)
    assert not r.returncode and result["ok"] and result["target"]==prop
    assert result["hypotheses"]==[t for ids,t in groups]
    command="\n#oma_guard reduction "+ns+".main "+prop+" "+" ".join(ns+"."+h for h in hs)+"\n#print axioms "+ns+".main\n"
    filename="Tail"+group+".lean"
    (guard/filename).write_bytes((("import OddSource\n" if odd else "import Parent\n")+candidate[candidate.index("namespace OMA."):]+command).encode())
    check=subprocess.run(["lean","-j1","-s65536",filename],cwd=guard,capture_output=True,encoding="utf8")
    log=check.stdout+check.stderr
    (guard/(group+".log")).write_bytes(log.encode())
    print(log[:650],flush=True)
    assert not check.returncode and "OMA guard: ok" in log and "sorryAx" not in log
    report=dict(group=group,file=name,sha256=sha(dest),chars=[len(t) for ids,t in groups],
                resolutions=len(done),derived=[ids for ids,t in groups],dag=digest if odd else sha(work/"meta.json"))
    (guard/(group+".json")).write_bytes((json.dumps(report,indent=2)+"\n").encode())

if any(g.startswith("422") for g in sys.argv[3:]):
    joined=(here/"Join.lean").read_text(encoding="utf8")
    source="import Parent\n"+joined.split("\n",1)[1]
    (guard/"OddSource.lean").write_bytes(source.encode())
    subprocess.run(["lean","-j1","-s65536","-o","OddSource.olean","OddSource.lean"],cwd=guard,check=True)
for group in sys.argv[3:]:
    build(group)
