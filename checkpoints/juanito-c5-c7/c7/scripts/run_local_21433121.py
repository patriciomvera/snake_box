#!/usr/bin/env python3
import os, sys, json, time, hashlib, subprocess, re, shutil, threading
from pathlib import Path

W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
P = W / "oma_check_tmp/pkg"
FC = W / "lean_env/FC"
O = W / "lean_env/oma_local_26b4f6bc"
PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
KEY = "vseven_delivery21433121"
REL = "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean"
CAND = W / "deliverable_21433121" / Path(REL).name
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

env = os.environ.copy()
for k in ["LEAN_PATH","LEAN_SRC_PATH","OMA_LINT_BASE_FILES","OMA_CHECK","OMA_CHECK_GIT_SOURCE","OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","OMA_PREVIEW_KEY","MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM"]:
    env.pop(k, None)
env.update(PATH=os.environ["HOME"]+"/.elan/bin:"+env["PATH"], LEAN_NUM_THREADS="1",
           OMA_FC=str(FC), OMA_LINT_BASE=PIN, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

def run(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True)

dest = W / ("local_check_" + time.strftime("%H%M%S"))
dest.mkdir()
print("DEST", dest, flush=True)
oma = dest / "oma"
subprocess.check_call(["cp","-a",str(O),str(oma)])
assert run(["git","rev-parse","HEAD"], oma).strip() == PIN
assert not run(["git","status","--porcelain"], oma).strip()
assert not run(["git","status","--porcelain"], FC).strip()
assert run(["git","rev-parse","HEAD"], FC).strip() == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

checker_manifest = []
for line in (P/"oma-objects.txt").read_text().splitlines():
    blob, h, f = line.split()
    assert sha(oma/f) == h, f
    assert run(["git","rev-parse",PIN+":"+f], oma).strip() == blob, f
    checker_manifest.append(f"{h}  {f}")
(dest/"checker.sha256").write_text("\n".join(checker_manifest)+"\n")
print("Verified", len(checker_manifest), "OMA objects", flush=True)

h = sha(CAND)
shutil.copy2(CAND, P/REL)
cases = json.loads((P/"cases.json").read_text())
cases[KEY]["sha256"] = h
(P/"cases.json").write_text(json.dumps(cases, indent=2)+"\n")
def update(manifest, files):
    out=[]
    for line in (P/manifest).read_text().splitlines():
        parts=line.split("  ",1)
        if len(parts)==2 and parts[1] in files:
            out.append(sha(P/parts[1])+"  "+parts[1])
        else: out.append(line)
    (P/manifest).write_text("\n".join(out)+"\n")
update("candidates.sha256", {REL})
update("SHA256SUMS", {REL,"cases.json","candidates.sha256"})
run(["sha256sum","--quiet","-c","SHA256SUMS"], P)

def measured(args, cwd, log):
    t0=time.time()
    peak=[0]
    with open(log,"w") as f:
        p=subprocess.Popen(args,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
        stop=threading.Event()
        def sample():
            while not stop.is_set():
                try:
                    procs={}
                    for d in os.listdir("/proc"):
                        if d.isdigit():
                            try:
                                s=Path("/proc",d,"stat").read_text()
                                rest=s[s.rfind(")")+2:].split()
                                procs[int(d)]=(int(rest[1]),int(rest[21])*os.sysconf("SC_PAGE_SIZE"))
                            except Exception: pass
                    tree={p.pid}
                    changed=True
                    while changed:
                        changed=False
                        for pid,(ppid,_) in procs.items():
                            if ppid in tree and pid not in tree:
                                tree.add(pid); changed=True
                    total=sum(procs[x][1] for x in tree if x in procs)
                    peak[0]=max(peak[0],total)
                except Exception: pass
                stop.wait(0.25)
        th=threading.Thread(target=sample); th.start()
        _,st,ru=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(st)
        stop.set(); th.join()
    return dict(exit=p.returncode, seconds=round(time.time()-t0,2),
                peak_tree_rss_mib=round(peak[0]/1048576,1),
                max_process_rss_mib=round(ru.ru_maxrss/1024,1))

lint=measured(["python3","-B",str(P/"validate.py"),str(oma),str(dest/"tests"),KEY],oma,dest/"lint.log")
print("LINT",lint,flush=True)
metrics=dict(candidate=str(CAND),sha256=h,bytes=CAND.stat().st_size,oma_commit=PIN,lint=lint)
if lint["exit"]==0:
    ident=(dest/"tests/identifier").read_text().strip()
    assert (oma/REL).read_bytes()==CAND.read_bytes()
    check=measured(["bash","tools/oma.sh","check",ident],oma,dest/"check.log")
    print("CHECK",check,flush=True)
    metrics["check"]=check
    if (oma/".oma/verdict.json").exists():
        shutil.copy2(oma/".oma/verdict.json",dest/"verdict.json")
        v=json.loads((dest/"verdict.json").read_text())
        metrics["verdict"]=v.get("verdict")
        print("VERDICT",v.get("verdict"),v.get("reason"),flush=True)
assert sha(CAND)==h
(dest/"metrics.json").write_text(json.dumps(metrics,indent=2)+"\n")
print(json.dumps(metrics,indent=2),flush=True)
