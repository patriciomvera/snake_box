import sys,json,base64,gzip,hashlib,re
c,k,lines,previous=json.loads(sys.argv[1])
sha=lambda x:hashlib.sha256(x).hexdigest()
rec=[l.split() for l in lines if l.startswith("Q7_TRI_RECEIPT ")]
marks=[l.split() for l in lines if l.startswith("ACTUAL_ACCEPTED ")]
assert len(marks)==1 and len(marks[0])==4 and marks[0][1:3]==[k,c["sha"]]
assert rec and all(len(r)==5 and r[1]==k for r in rec)
dig={r[2] for r in rec};assert len(dig)==1
n={int(r[3].split("/")[1]) for r in rec};assert len(n)==1
n=n.pop();assert len(rec)==n
p={int(r[3].split("/")[0]):r[4] for r in rec};assert set(p)==set(range(1,n+1))
b64="".join(p[i] for i in range(1,n+1))
z=base64.b64decode(b64,validate=True);assert sha(z)==next(iter(dig))
d=json.loads(gzip.decompress(z))
expected={"actual-result.json","ancestor-stage.log","ancestor-warm.log","ancestors.json","check.log","checked.sha256","lineage.json","lint.json","lint.log","verdict.json"}
reused=set(d)==expected-{'ancestors.json','ancestor-stage.log','ancestor-warm.log'}
assert set(d)==expected or reused
if reused:
 assert any(p['actualAccepted'] and p['orderedAncestors']==c['ancestors'] and p['checks']==10 for p in previous.values())
d={k:base64.b64decode(v,validate=True) for k,v in d.items()}
hashes={k:sha(v) for k,v in d.items()}
for name,data in d.items():
 assert not re.search(rb'gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|hf_[A-Za-z0-9]{25,}|sk-[A-Za-z0-9]{25,}',data)
checks=dict()
for l in d["checked.sha256"].decode().splitlines():
 h,f=l.split("  ");assert f not in checks;checks[f]=h
assert checks=={k:v for k,v in hashes.items() if k!="checked.sha256"}
v=json.loads(d["verdict.json"]);lint=json.loads(d["lint.json"]);a=json.loads(d["actual-result.json"]);lin=json.loads(d["lineage.json"]);anc=json.loads(d["ancestors.json"]) if not reused else None
assert hashes["verdict.json"]==marks[0][3]
assert lin["checkerRevision"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519" and lin["sourceSHA"]==c["sha"] and lin["target"]==c["target"] and lin["orderedAncestors"]==c["ancestors"]
assert a=={"accepted":True,"exit":0,"sourceSHA":c["sha"],"target":c["target"],"verdictPresent":True}
assert v["ok"] is True and v["verdict"]=="accepted" and v["target"]==c["target"] and v["file"]==c["file"] and v["type"]=="step" and not v["errors"]
assert lint["ok"] is True and lint["target"]==c["target"] and lint["file"]==c["file"] and lint["type"]=="step" and not lint["errors"]
assert lint["imports"]==c["parentModule"] and v["imports"]==c["parentModule"]
if not reused: assert anc["ok"] is True and not anc["errors"]
derived=["OMAReductions/R_"+p.rsplit("/",1)[1][:-5].replace(".","_")+".lean" for p,h in c["ancestors"][::-1]]
if not reused: assert anc["checked"]==derived,(anc,derived)
assert "OMA guard: ok" in v["log"] and "OMA_AUDIT_" in v["log"]
m=re.search(r"depends on axioms: \[([^\]]*)\]",v["log"],re.S);assert m
axiom=m[1];assert set(x.strip() for x in axiom.split(","))<=set(["propext","Classical.choice","Quot.sound"])
print(json.dumps(dict(sourceSHA=c["sha"],target=c["target"],verdictSHA=hashes["verdict.json"],orderedAncestors=c["ancestors"],rawSHA=sha(z),rawEncoding="base64(gzip(JSON fileName -> base64(rawBytes)))",rawCompressedBase64=b64,checks=len(hashes),fileSHA=hashes,ancestorCacheReuse=next((k for k,p in previous.items() if p["actualAccepted"] and p["orderedAncestors"]==c["ancestors"] and p["checks"]==10),None) if reused else None,actualAccepted=True,checkLog=d["check.log"].decode(),axioms=axiom)))
