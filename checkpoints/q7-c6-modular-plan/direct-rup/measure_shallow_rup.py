"""Exact positive-LRAT dependency audit of six shallow missing propositions.
No solver, model generation, or binary expansion. Root/learned subsuming
clauses are matched in original trace order; all source hashes are checked.
"""
from pathlib import Path
from array import array
import hashlib,json,subprocess,time,collections
T=json.load(open("shallow-targets.json"))
T=[x for x in T if (x["k"]=="pair6_delivery2" and x["h"] in (1,2)) or x["k"]=="pair6_delivery3"]
def filehash(p):
 with open(p,"rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def mls(ls):return sum(1<<(2*abs(x)+(x<0))for x in set(ls))
def analyze(g):
 start=time.monotonic()
 pat=[x for x in T if x["group"]==g]
 masks=[sum(1<<(2*v+int(t))for v,t in x["assumptions"])for x in pat]
 inv=[~m for m in masks]; matches=[[]for _ in masks]; nu=collections.Counter()
 manifest={n:h for h,n in (x.split()for x in open(g+"-inputs/SHA256SUMS"))}
 cnf=Path(g+"-inputs/exact"+g+".cnf"); assert filehash(cnf)==manifest[cnf.name]
 with cnf.open() as f:
  n,m=map(int,next(f).split()[2:]);roots=[0]+[mls(map(int,l.split()[:-1]))for l in f]
 assert len(roots)==m+1
 for i,w in enumerate(roots[1:],1):
  for j,t in enumerate(inv):
   if w&t==0:matches[j].append(i)
 ids=array("I");off=array("I",[0]);refs=array("I");total=0
 first={};sha=hashlib.sha256()
 fp=subprocess.Popen(["tar","--zstd","-xOf","Q7-six-"+g+"-regenerated-LRAT.tar.zst","exact"+g+".lrat"],stdout=subprocess.PIPE)
 for line in fp.stdout:
  sha.update(line);a=line.split()
  if a[1]==b"d":continue
  i=int(a[0]);k=a.index(b"0");w=mls(map(int,a[1:k]));r=list(map(int,a[k+1:-1]))
  assert r and min(r)>0 and max(r)<i
  ids.append(i);refs.extend(r);off.append(len(refs));total+=1
  for j,t in enumerate(inv):
   if w&t==0:matches[j].append(i);first.setdefault(i,w)
 assert fp.wait()==0 and sha.hexdigest()==manifest["exact"+g+".lrat"];assert first[ids[-1]]==0
 print(g,"first pass",total,len(refs),"direct candidates",len(set().union(*map(set,matches))),"target candidate counts",collections.Counter(len(x)for x in matches),"sec",time.monotonic()-start,flush=True)
 # Exact graph closure for every candidate; union only its required ordered
 # positive-hint dependencies. There is no binary-resolution reconstruction.
 ix=array("i",[-1])*(ids[-1]+1)
 for j,i in enumerate(ids):ix[i]=j
 seen=array("I",[0])*len(ix);epoch=0;cache={}
 for i in sorted(set().union(*map(set,matches))):
  epoch+=1;stack=[i];a=h=r=0
  while stack:
   x=stack.pop()
   if seen[x]==epoch:continue
   seen[x]=epoch;j=ix[x]
   if j<0:
    assert 0<x<=m;r+=1;continue
   a+=1;rr=refs[off[j]:off[j+1]];h+=len(rr);stack.extend(rr)
  cache[i]=(a,h,r)
 rows=[]
 for x,mm,ls in zip(pat,masks,matches):
  i=min(ls,key=lambda v:cache[v]+(v,))
  a,h,r=cache[i];z=roots[i]if i<=m else first[i]
  rows.append(dict(x,target_mask=str(mm),direct_clause_mask=str(z),best_lrat_id=i,exact_direct_candidate_count=len(ls),rup_additions=a,ordered_hints=h,roots=r,strictly_subsumes=z!=mm,added_root=i<=m))
 out=[]
 for k in sorted({(x["k"],x["h"])for x in rows}):
  subset=[x for x in rows if (x["k"],x["h"])==k]
  nodes=set();roots_used=set();stack=[x["best_lrat_id"]for x in subset]
  aa=hh=0
  while stack:
   x=stack.pop();j=ix[x]
   if j<0:roots_used.add(x);continue
   if x in nodes:continue
   nodes.add(x);aa+=1;rr=refs[off[j]:off[j+1]];hh+=len(rr);stack.extend(rr)
  out.append({"group":k[0]+str(k[1]),"clauses":len(subset),"rup_additions":aa,"ordered_hints":hh,"roots":len(roots_used),"targets_direct_nonempty":sum(x["direct_clause_mask"]!="0"for x in subset),"full_empty_required":sum(x["direct_clause_mask"]=="0"for x in subset)})
 print(g,"measurements",out,"sec",time.monotonic()-start,flush=True)
 def closure(tgt):
  use=bytearray(ids[-1]+1);aa=hh=0
  for i in tgt:use[i]=1
  for j in reversed(range(len(ids))):
   if use[ids[j]]:
    aa+=1;rr=refs[off[j]:off[j+1]];hh+=len(rr)
    for x in rr:use[x]=1
  return dict(targets=len(tgt),rup_additions=aa,ordered_hints=hh,roots=sum(use)-aa)
 json.dump(dict(group=g,original_lrat_sha256=sha.hexdigest(),original_cnf_sha256=manifest[cnf.name],trace_additions=total,trace_refs=len(refs),targets=rows,unions=out,full_refutation=closure([ids[-1]]),six_shallow_union=closure(sorted({x["best_lrat_id"]for x in rows}))),open(g+"-shallow-direct-rup.json","w"),indent=2)
for g in ("R7","R21"):analyze(g)
