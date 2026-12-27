"""Generate exact reachable positive-RUP modules from the archived traces, no solver."""
from pathlib import Path
import sys,hashlib,json
sys.path.insert(0,str(Path('../c5triangle').resolve()))
import gen_rup_chunks as r
g=sys.argv[1] if len(sys.argv)>1 else 'A'
tag='Triple'+g+'Rup'
base=Path('private-triples')/('Triple'+g+'-inputs')
out=Path('private-triples')/('Triple'+g+'-direct')
cnf=base/f'exactTriple{g}.cnf';lrat=base/f'exactTriple{g}.lrat'
roots,rows,words,last=r.parse(cnf,lrat)
used=sorted({int(x) for _,_,rr in rows for x in rr if x<len(roots)})
p=json.loads((out/'provider.json').read_text())
assert used==p['used_root_ids']
chunked='--chunked' in sys.argv
from chunked_rup_assembly import assembly
provider={i:((-1-j//32,j%32) if chunked else (-1,j))for j,i in enumerate(used)}
j=k=0;meta=[]
while j<len(rows):
 end=j; seen=set(); inp=set();hc=0
 while end<len(rows) and end-j<200:
  i,w,rr=rows[end]
  if end>j and hc+len(rr)>1800:break
  inp.update(x for x in rr if x not in seen);seen.add(i);hc+=len(rr);end+=1
 assert end>j
 I=sorted(inp);slots={i:u for u,i in enumerate(I)};ts=[]
 for i,w,rr in rows[j:end]:
  ts.append((w,len(rr),r.pack15([slots[x] for x in rr])));slots[i]=len(slots)
 O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
 outs=[(slots[i],words[i])for i in O]
 bn,bs=r.source_block(tag,k,[words[i]for i in I],ts,outs)
 an,az=(assembly if chunked else r.source_assembly)(tag,k,provider,I)
 assert len(bs.encode())<=512*1024 and len(az.encode())<=512*1024
 (out/(bn+'.lean')).write_text(bs);(out/(an+'.lean')).write_text(az)
 for oi,i in enumerate(O):provider[i]=(k,oi)
 meta.append(dict(block=k,start=j,end=end,hints=hc,inputs=len(I),outputs=len(O),source_bytes=len(bs.encode()),assembly_bytes=len(az.encode()),block_sha256=hashlib.sha256(bs.encode()).hexdigest(),assembly_sha256=hashlib.sha256(az.encode()).hexdigest()))
 j=end;k+=1
 assert k<=100000
assert rows[-1][1]==0 and provider[rows[-1][0]][0]==k-1
lastA=f'{tag}A{k-1:05d}';lastB=f'{tag}B{k-1:05d}'
valid = f'Q7Direct.{tag}RootChunks.ValidRoots f' if chunked else f'∀ w ∈ Q7Direct.{tag}Roots.words, Sat f (val w)'
providerModule = f'Triple{g}ChunkValidity' if chunked else f'Triple{g}RootProvider'
providerLemma = 'chunkValidity' if chunked else 'rootsSound'
(out/(tag+'Refutation.lean')).write_text(f"""import {lastA}
namespace Q7Direct.{tag}
open Q7Rup
theorem refutes {{f : Nat → Bool}} (h : {valid}) : False := by
  have z := Q7Direct.{lastA}.sound h 0 (by decide)
  exact refute z
end Q7Direct.{tag}
#print axioms Q7Direct.{tag}.refutes
""")
(out/(tag+'Geometry.lean')).write_text(f"""import {tag}Refutation
import {providerModule}
namespace Q7.OrbitH7
open Wedge
set_option maxHeartbeats 4000000 in
theorem complete (z : Z) (injz : Function.Injective z) (rel : ZRel z)
    (side : (z 0).1≠(z 51).1) (l : List Nat)
    (holes : ((List.range 64).filter fun x => !l.contains x).length=19)
    (seen : ∀ x,x∈l ↔ ∃ i,(z i).2.val=x)
    (dbl : ∀ x∈ports, ZDouble z x) : False := by
  obtain ⟨p,d,w,h⟩ := makePhysical z injz rel side l holes seen dbl
  exact Q7Direct.{tag}.refutes (Triple{g}Root.{providerLemma} h)
end Q7.OrbitH7
#print axioms Q7.OrbitH7.complete
""")
(out/'blocks.json').write_text(json.dumps(dict(tag=tag,cnf_sha256=hashlib.file_digest(cnf.open('rb'),'sha256').hexdigest(),lrat_sha256=hashlib.file_digest(lrat.open('rb'),'sha256').hexdigest(),root_count=len(used),reachable_additions=len(rows),ordered_hints=sum(len(rr)for _,_,rr in rows),blocks=meta),indent=2)+'\n')
print(tag,k,'exact independent packets',len(rows),'RUP steps',sum(len(rr)for _,_,rr in rows),'hints, source bytes',sum(v['source_bytes']+v['assembly_bytes']for v in meta),flush=True)
