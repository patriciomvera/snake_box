#!/usr/bin/env python3
"""Source-only recursive closure auditor. No solver, Lean, network, or dispatch."""
import argparse, hashlib, json, pathlib, re
H=lambda b:hashlib.sha256(b).hexdigest()
ALLOWED={"propext","Classical.choice","Quot.sound"}
CHECKER="26b4f6bc54ca49aa93a9f51111849daac01d9519"
HEX=re.compile(r"[0-9a-f]{64}\Z")
def need(cond,msg):
    if not cond: raise ValueError(msg)
def safe(base,name):
    p=(base/name).resolve(); need(p.is_relative_to(base.resolve()),"unsafe relative path")
    return p
def digest(hs):
    need(len(hs)>=2 and all(HEX.fullmatch(x) for x in hs),"invalid source lineage")
    a=hashlib.sha256(bytes.fromhex(hs[0])+bytes.fromhex(hs[1])).digest()
    for x in hs[2:]: a=hashlib.sha256(a+bytes.fromhex(x)).digest()
    return a.hex()
def validate_receipt(base,n,r):
    """Each receipt pointer references immutable raw JSON, not a job-status claim."""
    p=safe(base,r["raw_path"]); b=p.read_bytes()
    need(H(b)==r["raw_sha256"],"raw JSON digest mismatch "+str(p))
    raw=json.loads(b); f=raw["files"]
    need(raw["key"]==n["key"],"receipt key mismatch")
    need(raw["source_sha256"]==r["source_sha256"],"raw/source mismatch")
    need(r["source_sha256"]==n["source_sha256"] or r.get("direct_replacement") is True,"unapproved source replacement")
    expected=n["ordered_ancestors"]; order=digest([a[1] for a in expected]+[r["source_sha256"]])
    need(order==r["ordered_chain_digest"]==raw["ordered_chain_digest"],"ordered chain mismatch")
    listed={}
    for row in f["checked.sha256"].splitlines():
        h,name=row.split("  ",1)
        need(HEX.fullmatch(h) and name not in listed and name in f,"bad checked.sha256 row")
        need(H(f[name].encode())==h,"raw member mismatch "+name)
        listed[name]=h
    need({"verdict.json","lint.log","check.log","metrics.txt","tests/identifier","tests/lint.json","tests/ancestors.json","tests/lineage.json"} <= set(listed),"incomplete raw checksum inventory")
    v,t,a,li=[json.loads(f[x]) for x in ["verdict.json","tests/lint.json","tests/ancestors.json","tests/lineage.json"]]
    need(v["ok"] and v["verdict"]=="accepted" and a["ok"],"non-accepted checker verdict")
    need(li["rev"]==CHECKER and li["sha256"]==r["source_sha256"],"checker/source mismatch")
    need(all(v.get(k)==t.get(k) for k in ["file","theorem","imports","target","hypotheses","prerequisite","type","polarity"]),"lint/verdict disagreement")
    direct=r.get("direct_replacement") is True
    children=[] if direct else n["children"]
    problem=n["target"]+(".R1" if children else "")
    need(v["problem"]==problem and len(v.get("hypotheses",[]) or [])==len(children),"actual target/hypotheses mismatch")
    need(v["file"]==(r["file"] if direct else n["file"]),"candidate path mismatch")
    need("OMA guard: ok" in v["log"],"missing checker guard")
    ax=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"])
    need(ax is not None and set(re.split(r",\s*",ax[1].strip()))-{"","propext","Classical.choice","Quot.sound"}==set(),"axiom guard")
    got=re.findall(r"Proposed ancestor (\S+) ([0-9a-f]{64})",f["lint.log"])
    need(got==[(pathlib.PurePosixPath(x).name,y) for x,y in expected],"ancestor order mismatch")
    need(r.get("provider") and r.get("provider_run") is not None,"missing actual receipt provenance")
    return {"key":n["key"],"source_sha256":r["source_sha256"],"ordered_chain_digest":order,"raw_sha256":r["raw_sha256"],"direct_replacement":direct,"provider":r["provider"],"provider_run":r["provider_run"]}
def main():
    p=argparse.ArgumentParser();p.add_argument("manifest",type=pathlib.Path);args=p.parse_args()
    m=json.loads(args.manifest.read_bytes()); base=args.manifest.parent.resolve()
    need(m["checker"]==CHECKER,"unexpected checker pin")
    nodes=m["nodes"];root=m["root"];receipts=m["receipts"]
    need(set(receipts)<=set(nodes),"unknown receipt key")
    seen=set();edges=[]
    def old(k):
        need(k not in seen and k in nodes,"non-tree or missing node "+k)
        seen.add(k);n=nodes[k];need(n["key"]==k,"node key mismatch")
        for child in n["children"]:
            need(isinstance(child,str),"invalid child")
            edges.append([k,child]);old(child)
    old(root);need(seen==set(nodes),"graph contains unreachable nodes")
    checked={k:validate_receipt(base,nodes[k],r) for k,r in receipts.items()}
    missing=[];used={};covered=set()
    def cover(k):
        need(k not in covered,"double coverage "+k);covered.add(k)
        for child in nodes[k]["children"]:cover(child)
    def visit(k):
        if k not in checked:
            missing.append(k)
            return
        c=checked[k];used[k]=c
        if c["direct_replacement"]:cover(k);return
        need(k not in covered,"duplicate coverage "+k);covered.add(k)
        for child in nodes[k]["children"]:visit(child)
    visit(root)
    need(not(set(checked)-set(used)),"receipt outside active recursive walk; archive separately")
    complete=not missing and covered==seen
    out={"checker":CHECKER,"root":root,"complete":complete,"original_nodes":len(seen),"original_edges":len(edges),"covered_original_nodes":len(covered),"actual_used_receipts":len(used),"missing_frontier":missing,"actual":used,"edges":edges}
    print(json.dumps(out,indent=2,sort_keys=True))
    if not complete:raise SystemExit(2)
if __name__=="__main__":main()
