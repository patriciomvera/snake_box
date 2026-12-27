"""Check the saved records locally. With --main also verify the parent merge and check the target paths on upstream main. No submission or compilation."""
import hashlib, json, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent
kit = root.parent / "h2-seven"
up = "lefttosolve2/open-math-agents"
prefix = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2"
source = (kit/"oma-main.txt").read_text().strip()
expected = {"c2":(1,1,3), "c3":(1,2,3), "c4":(1,3,2), "pair":(1,4,4),
            "c5":(2,1,3), "c6":(2,2,3), "c7":(2,3,2)}

def need(ok, reason):
    if not ok:
        raise SystemExit(reason)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def run(*args):
    return subprocess.check_output(args,text=True).strip()

def api(path):
    return json.loads(run("gh","api","repos/"+up+"/"+path))

def validate(key, i, j, n):
    directory = root/key
    status = json.loads((directory/"status.json").read_text())
    lint = json.loads((directory/"statement.json").read_text())
    log = " ".join((directory/"check.log").read_text().split())
    parent = f"{prefix}.H{i}.R1"
    target = f"{parent}.H{j}"
    fn = "reductions/"+target+".R1.lean"
    ref = "OMA.R_"+parent.replace(".","_")+".H"+str(j)
    name = "OMA.R_"+target.replace(".","_")+"_R1.main"
    need(status["verdict"]=="accepted" and status["kind"]=="reduction",key+" lacks a reduction verdict")
    need(status["checked_on"]==source and status["key"]==key,key+" revision")
    need(lint["ok"] and len(lint["hypotheses"])==status["hypotheses"]==n,key+" premises")
    for attr, value in (("prerequisite","reductions/"+parent+".lean"),("target",ref),("file",fn),("theorem",name)):
        need(lint[attr]==status[attr]==value,key+" "+attr)
    need(digest((kit/fn).read_bytes())==status["sha256"],key+" source hash")
    need("Client exit 0" in log and "OMA guard: ok" in log and "ACCEPTED: kernel accepted" in log,key+" guard")
    need("Verified "+target+".R1" in log and source in log,key+" proof identity")
    ax=status["axioms"]
    need(set(ax)<={"propext","Classical.choice","Quot.sound"} and
         ("'"+name+"' depends on axioms: ["+", ".join(ax)+"]") in log,key+" axioms")
    need(not any(w in log for w in ["sorryAx","REJECTED:","FAULT:"]),key+" invalid verdict")
    print(key,fn,n,"hypotheses",status["sha256"])
    return fn

for area,manifest in [(kit,"SHA256SUMS"),(kit,"reductions.sha256"),(root,"SHA256SUMS")]:
    for row in (area/manifest).read_text().splitlines():
        h, f = row.split()
        need(digest((area/f).read_bytes())==h,"corrupt "+str(area/f))
names=[validate(key,*value) for key,value in expected.items()]
need(set(names)=={f"reductions/{p.name}" for p in (kit/"reductions").glob("*.lean")},"candidate list differs")
if sys.argv[1:]==[]:
    print("Seven saved checker records match their sources. No upstream requests made.")
    sys.exit(0)
need(sys.argv[1:]==["--main"],"usage: python3 verify.py [--main]")
pr=api("pulls/335136")
need(pr["merged"] and pr["merged_at"] and pr["base"]["ref"]=="main","HOLD until PR 335136 merges on main")
need(pr["head"]["sha"]==source,"PR head changed, reconcile the exact parents")
rev=api("commits/main")["sha"]
with tempfile.TemporaryDirectory() as tmp:
    def git(*a):
        return run("git","-C",tmp,*a)
    git("init","-q")
    git("remote","add","origin","https://github.com/"+up+".git")
    git("fetch","--depth=1","--filter=blob:none","--no-tags","origin",rev)
    for line in (kit/"oma-objects.txt").read_text().splitlines():
        blob,sha,path=line.split()
        head=git("rev-parse",rev+":"+path)
        if head==blob:continue
        need(path=="data/catalog.json","check upstream drift in "+path)
        def catalog(pin):
            b=subprocess.check_output(["curl","--proto","=https","-fsSL","--retry","3","https://raw.githubusercontent.com/"+up+"/"+pin+"/"+path])
            if pin==source:need(digest(b)==sha,"old catalog mismatch")
            else:need(hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==head,"catalog Git blob mismatch")
            data=json.loads(b)
            return data["meta"]["upstreamCommit"],[p for p in data["problems"] if p["id"].startswith("SnakeInBox.")]
        need(catalog(source)==catalog(rev),"SnakeInBox catalogue or upstream pin changed")
    paths=set()
    for fn in names:
        paths.add(fn)
        step=fn[len('reductions/'):-len('.R1.lean')]
        while True:
            paths.add("proofs/"+step+".lean")
            if not re.search(r"\.R\d+\.H\d+$",step):break
            step=step.rsplit('.',2)[0]
    conflict=git("--literal-pathspecs","ls-tree","--name-only",rev,"--",*sorted(paths))
    need(not conflict,"Already occupied or solved: "+conflict)
    need(not api("pulls?state=all&head=patriciomvera:q7-seven-51066967933"),"A submission from this branch exists")
    print("Merged parents and open paths confirmed on",rev)
