"""Test complete C6 reductions in a disposable pinned OMA checkout, without submitting."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from six import encode
from trace import sha

here = Path(__file__).resolve().parent
terminal = here.parents[2]/"q7-terminal"
oma, staging, out = (Path(a).resolve() for a in sys.argv[1:])
os.environ["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
scratch = out/"guard433"
scratch.mkdir(exist_ok=True)
version = subprocess.check_output(["lean","--version"],cwd=scratch,text=True)
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
pin = (terminal/"oma-main.txt").read_text().strip()
assert __debug__ and subprocess.check_output(["git","rev-parse","HEAD"],cwd=oma,text=True).strip()==pin
for line in (terminal/"oma-objects.txt").read_text().splitlines():
    blob,h,name = line.split()
    assert sha(oma/name)==h, name
os.environ.update(OMA_LINT_BASE=pin, OMA_LINT_MERGED="1", LEAN_PATH=str(scratch), PYTHONUTF8="1")
cases = json.loads((terminal/"cases.json").read_text())
parent = cases["pair6_delivery0"]
def stage(name, b):
    p = oma/name
    assert not p.exists() or p.read_bytes()==b
    if not p.exists():
        p.write_bytes(b)
def lint(name):
    v = subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",name,"data/catalog.json"],
                       cwd=oma, capture_output=True, encoding="utf8")
    assert not v.stderr, v.stderr
    result = json.loads(v.stdout)
    assert v.returncode == int(not result["ok"])
    print(name, result["errors"], flush=True)
    return result
def lean(stem, source, module=False):
    (scratch/(stem+".lean")).write_bytes(source.encode())
    cmd=["lean","-j1","-s65536"]+(["-o",stem+".olean"] if module else [])+[stem+".lean"]
    r=subprocess.run(cmd,cwd=scratch,encoding="utf8",capture_output=True)
    log=r.stdout+r.stderr
    (scratch/(stem+".log")).write_bytes(log.encode())
    print(stem, r.returncode,log[:350],flush=True)
    assert not r.returncode and "sorryAx" not in log
    if "#oma_guard " in source:
        assert "OMA guard: ok" in log and "depends on axioms:" in log
    return log
guard=(oma/"tools/oma_guard.lean").read_text(encoding="utf8")
def command(result):
    th=result["theorem"]
    return "\n#oma_guard reduction "+th+" "+result["target"]+" "+" ".join(
        th[:-5]+".H"+str(i+1) for i in range(len(result["hypotheses"])))+"\n#print axioms "+th+"\n"
for k in ("odd4_delivery422","odd4_delivery4224"):
    case=cases[k]
    for name in case["inputs"]+[case["file"]]:
        stage("reductions/"+Path(name).name,(terminal/name).read_bytes())
    test=lint(case["file"])
    assert test["ok"] and len(test["hypotheses"])==case["subgoals"]
for name in parent["inputs"]:
    stage("reductions/"+Path(name).name,(terminal/name).read_bytes())
assert sha(terminal/parent["file"])==parent["sha256"]
body=(terminal/parent["file"]).read_text(encoding="utf8")
stage(parent["file"],body.encode())
res=lint(parent["file"])
assert res["ok"] and len(res["hypotheses"])==3
ancestor=(terminal/parent["inputs"][-1]).read_text(encoding="utf8")
statement=ancestor.split("def H1 : Prop :=\n")[1].split("\ndef H2")[0].strip()
exact=(here.parent/"local-joins/SixCheck26.lean").read_text(encoding="utf8")
assert statement in exact
lean("Original", "import Lean\ndef "+res["target"]+" : Prop :=\n"+statement+"\n",True)
lean("Parent","import Original\n"+guard+"\n"+body[body.index("namespace OMA."):]+command(res),True)
def balanced(words):
    if len(words)<=32:
        return "(["+",".join(words)+"] : List Nat)"
    mid=len(words)//2
    return "("+balanced(words[:mid])+" ++ "+balanced(words[mid:])+")"
def formula(words):
    return "(∀ w ∈ ("+balanced(words)+" : List Nat), ∃ j : Nat, let k := (w >>> (13*j)) % 8192; k ≠ 0 ∧ f (k / 2) = (k % 2 == 0))"
reports={}
assert "OMA guard: ok" in (scratch/"Parent.log").read_text()
for tag in ("pair6_delivery0","pair6_delivery1"):
    verdict=json.loads((here.parent/(tag+".verdict.json")).read_text(encoding="utf8"))
    receipt=json.loads((here.parent/(tag+".receipt.json")).read_text(encoding="utf8"))
    assert sha(here.parent/(tag+".verdict.json"))==receipt["verdict_sha256"]
    assert verdict["verdict"]=="accepted" and "OMA guard: ok" in verdict["log"]
    assert all(sha(terminal/name)==h for name,h in receipt["paths"].items())

for port, child in ((7,2),(21,3)):
    group="R"+str(port)
    step=512
    idx=json.loads((out/group/"index.json").read_text())[0]
    path=out/group/"512.txt"
    assert idx["step"]==step and sha(path)==idx["sha256"]
    parts=path.read_text(encoding="utf8").splitlines()
    words=[word for part in parts for word in part.split(" ∈ ([")[1].split("] : List Nat")[0].split(",")]
    ref=json.loads((here.parent/"boundaries-six"/(group+".boundary.json")).read_text())["frontiers"][0]
    assert hashlib.sha256(("["+",".join(words)+"]").encode()).hexdigest()==ref["sha256"]
    roots=[encode(int(row.split()[1])) for row in (staging/"ExactBridges"/group/"root_ids").read_text().splitlines()]
    bits=[x+off for x in [0,12,48,port] for off in (1,65,193)]
    good="∃ f : Nat → Bool, (∀ i ∈ "+str(bits)+", f i = true) ∧\n"+formula(roots)+" ∧\n"+formula(words)
    original=res["hypotheses"][child-1]
    assert original.startswith("¬ ∃ ")
    target=parent["target"]+".R1.H"+str(child)
    name="reductions/"+target+".R1.lean"
    mod="R_"+target.rsplit(".",1)[0].replace(".","_")
    ns="OMA."+mod+"_H"+str(child)+"_R1"
    prop="OMA."+mod+".H"+str(child)
    candidate=f"""import OMAReductions.{mod}
import Mathlib
namespace {ns}
set_option maxHeartbeats 4000000 in
def H1 : Prop :=
({original[2:]}) → {good}
set_option maxHeartbeats 4000000 in
def H2 : Prop :=
¬ ({good})
theorem main : H1 → H2 → {prop} := by
  intro link close witness
  exact close (link witness)
end {ns}
"""
    stage(name,candidate.encode())
    result=lint(name)
    assert result["target"]==prop and result["theorem"]==ns+".main"
    assert len(result["hypotheses"])==2
    assert result["errors"]==[f"H{i} is longer than 2000 characters" for i in (1,2)]
    reports[group]=dict(sha256=sha(oma/name),bytes=len(candidate.encode()),chars=list(map(len,result["hypotheses"])),errors=result["errors"])

    # The guard command was already registered by Parent. Keep its original budget.
    lean("Check"+group,"import Parent\n"+candidate[candidate.index("namespace OMA."):]+command(result))
    reports[group]["guard"]="ok"
    cuts=json.loads((here.parent/"boundaries-six"/(group+".boundary.json")).read_text())["frontiers"]
    reports[group]["shortest_word_list"]=min(x["characters"] for x in cuts)
    assert reports[group]["shortest_word_list"]>4*2000
(scratch/"lint.json").write_bytes((json.dumps(reports,indent=2)+"\n").encode())
