"""Recover the private restricted DAG and measure live derived clauses without carrying root slots."""
from array import array
import json
from pathlib import Path
import sys
from six import bank, encode
from trace import graph, sha

def recover(group, staging, out):
    d = out/group
    p = d/"inputs" if group=="R7" else staging/"R21-inputs"
    archived = staging/"ExactBridges"/group
    for row in (archived/"hashes").read_text().splitlines():
        h, name = row.split()
        assert sha(p/name)==h
    for name in ("root_ids","trim.log"):
        assert sha(p/name)==sha(archived/name)
    spec=json.loads((bank/(group+".boundary.json")).read_text())
    base, masks, A, B, K, visible, goal, roots = graph(p,d)
    n=len(A)
    start=len(base)
    bits={x+off for x in [0,12,48,int(group[1:])] for off in (1,65,193)}
    alias=array("I",range(n))
    for i in range(start,n):
        if not visible[i]:
            continue
        a,b,k=alias[A[i]],alias[B[i]],K[i]
        A[i],B[i]=a,b
        u,v=masks[a],masks[b]
        if k in bits:
            r=b
        elif not u & (1<<(2*k)):
            r=a
        elif not v & (2<<(2*k)):
            r=b
        else:
            masks[i]=(u^(1<<(2*k))) | (v^(2<<(2*k)))
            continue
        # The restricted node copies its surviving parent. Do not merge merely similar clauses.
        masks[i]=masks[r]
        assert r<i and masks[i]==masks[r]
        alias[i]=r
    stop=alias[goal]
    assert not masks[stop] & ~sum(2<<(2*k) for k in bits)
    last=array("I",[0])*n
    last[stop]=n
    for i in reversed(range(start,n)):
        if last[i]:
            assert alias[i]==i
            for x in A[i],B[i]:
                if not last[x]:
                    last[x]=i
    print(group,"restricted goal",stop,flush=True)
    work=d/"dag"
    work.mkdir(exist_ok=True)
    for name,values in (("left",A),("right",B),("pivot",K),("last",last),("alias",alias)):
        with (work/name).open("wb") as f:
            values.tofile(f)
    with (work/"masks").open("wb") as f:
        for offset in range(0,n*masks.width,1<<23):
            f.write(masks.data[offset:offset+(1<<23)])
    meta=dict(group=group,base=start,n=n,width=masks.width,goal=stop,
              pins=sorted(bits),roots=sum(bool(v) for v in last[:start]))
    live={}
    cuts=[]
    step=0
    total=1
    peak=0
    best={}
    ref={r["step"] for r in spec["frontiers"]}
    for i in range(start,n):
        if not last[i]:
            continue
        step+=1
        for x in A[i],B[i]:
            if x>=start and last[x]==i and x in live:
                total-=live.pop(x)
        size=len(encode(masks[i]))+1
        live[i]=size
        total+=size
        peak=max(total,peak)
        if step in ref:
            cuts.append([step,len(live),total])
        if step<=512 or step%24576==0:
            if step in (32,64,128,256,512) or step%983040==0:
                print(group,step,len(live),total,flush=True)
        if total<=1700:
            best[step//24576]=[step,i,len(live),total]
    assert step==spec["resolutions"] and len(live)==1 and stop in live
    masks.close()
    meta.update(steps=step,peak=peak,first=cuts[0],last=cuts[-1],small=list(best.values()))
    (work/"cuts.json").write_text(json.dumps(cuts))
    meta["sha256"]={name:sha(work/name) for name in ("left","right","pivot","last","alias","masks","cuts.json")}
    (work/"meta.json").write_bytes((json.dumps(meta,indent=2)+"\n").encode())
    print(group,"small",len(best),list(best.values())[:3],flush=True)

if __name__=="__main__":
    assert __debug__ and sys.byteorder=="little" and array("I").itemsize==4
    staging,out=(Path(v).resolve() for v in sys.argv[1:3])
    assert not out.is_relative_to(Path(__file__).resolve().parents[4])
    for group in sys.argv[3:]:
        assert group in ("R7","R21")
        recover(group,staging,out)
