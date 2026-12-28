#!/usr/bin/env python3
# Convert an exact already-existing source-only Q7Rup terminal to bounded chronological blocks.
# No solver, no new proof search. The caller must verify the new candidate with the unchanged checker.
import re,json,hashlib,pathlib,sys
assert len(sys.argv)==2, 'usage: bounded-direct-rup.py EXACT_SOURCE.lean'
s=pathlib.Path(sys.argv[1]).read_text()
ws=[int(x,0) for x in re.search(r"def ws : List Nat := \[(.*?)\]\n",s,re.S)[1].split(",")]
tsmatch=re.search(r"def ts : List Step := \[(.*?)\]\n",s,re.S);ts=[(int(a,0),int(n),int(c,0)) for a,n,c in re.findall(r"⟨(0x[0-9a-f]+|\d+),(\d+),(0x[0-9a-f]+|\d+)⟩",tsmatch[1])]
os=[(int(a),int(b,0)) for a,b in re.findall(r"\((\d+),(0x[0-9a-f]+|\d+)\)",re.search(r"def os : List \(Nat × Nat\) := \[(.*?)\]\n",s,re.S)[1])]
def val(w):
 m=0
 while w:m|=1<<(w%8192);w//=8192
 return m
allw=ws+[a for a,n,c in ts];masks=list(map(val,allw));rows=[]
for i,(w,n,c) in enumerate(ts):
 refs=[];a=val(w)
 for j in range(n):
  ref=c%32768;c//=32768;assert ref<len(ws)+i
  refs.append(ref);d=masks[ref]&~a
  if d==0:assert j==n-1;break
  assert d&(d-1)==0
  a|=1<<(d.bit_length()-1^1)
 else:raise RuntimeError("no conflict")
 assert c==0;rows.append((w,refs))
for a,b in os:assert allw[a]==b
blocks=[];lo=0;hs=0
for i,(w,refs) in enumerate(rows):
 if (hs+len(refs)>1200 or i-lo>=200) and i>lo:blocks.append((lo,i));lo=i;hs=0
 hs+=len(refs)
blocks.append((lo,len(rows)))
provider={i:(0,i) for i in range(len(ws))};final={x[0] for x in os};stats=[];banks=[ws];src=[]
def fmt(xs,f):return "["+", ".join(f(x) for x in xs)+"]"
def pairs(x):return f"({x[0]},{x[1]})"
def oppairs(x):return f"({x[0]},{hex(x[1])})"
def build_allgood(name,b):
 names=["ws"]+[f"outWords{i}" for i in range(b)]
 return f"  have ag : ∀ b ∈ {name}, ∀ w ∈ b, Sat f (val w) := by\n    intro b hb\n    simp only [{name}, List.mem_cons, List.not_mem_nil, or_false] at hb\n"+("    subst b\n    exact rg\n" if b==0 else "    rcases hb with "+"|".join("rfl" for _ in names)+"\n    · exact rg\n"+"".join(f"    · exact good{i} f rg\n" for i in range(b)))
for b,(lo,hi) in enumerate(blocks):
 L=len(ws)+lo;H=len(ws)+hi;external=sorted({j for _,refs in rows[lo:hi] for j in refs if j<L})
 later={j for _,rr in rows[hi:] for j in rr if L<=j<H}|{j for j in final if L<=j<H}
 outs=sorted(later);refs=[provider[j] for j in external];local={j:i for i,j in enumerate(external)};local.update({j:len(external)+j-L for j in range(L,H)})
 seed=[allw[j] for j in external];assert [banks[x][y] for x,y in refs]==seed
 prog=[(w,len(rr),sum(local[j]<<(15*i) for i,j in enumerate(rr))) for w,rr in rows[lo:hi]]
 localm=list(map(val,seed))
 for w,n,c in prog:
  a=val(w)
  for j in range(n):
   ref=c%32768;c//=32768;d=localm[ref]&~a
   if d==0:assert j==n-1;break
   assert d&(d-1)==0;a|=1<<(d.bit_length()-1^1)
  else:raise RuntimeError("local no conflict")
  assert c==0;localm.append(val(w))
 out=[(local[j],allw[j]) for j in outs];assert all(localm[i]==val(w) for i,w in out)
 for i,j in enumerate(outs):provider[j]=(b+1,i)
 banks.append([w for _,w in out]);stats.append(dict(chunk=b,rows=hi-lo,hints=sum(len(rr) for _,rr in rows[lo:hi]),seeds=len(seed),outputs=len(out)))
 names=["ws"]+[f"outWords{i}" for i in range(b)]
 src.append(f"\ndef prior{b} : List (List Nat) := [{', '.join(names)}]\ndef refs{b} : List (Nat × Nat) := {fmt(refs,pairs)}\ndef seed{b} : List Nat := {fmt(seed,hex)}\ndef prog{b} : List Step := {fmt(prog,lambda t:f'⟨{hex(t[0])},{t[1]},{hex(t[2])}⟩')}\ndef out{b} : List (Nat × Nat) := {fmt(out,oppairs)}\ndef outWords{b} : List Nat := (out{b}).map Prod.snd\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem seedMatch{b} : seed{b} = gather prior{b} refs{b} := by decide +kernel\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem refsOK{b} : indexOK prior{b} refs{b} = true := by decide +kernel\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\ntheorem checked{b} : check seed{b} prog{b} out{b} = true := by decide +kernel\ntheorem good{b} (f : Nat → Bool) (rg : ∀ w ∈ ws, Sat f (val w)) : ∀ w ∈ outWords{b}, Sat f (val w) := by\n"+build_allgood(f"prior{b}",b)+f"  have sg : ∀ w ∈ seed{b}, Sat f (val w) := by\n    rw [seedMatch{b}]\n    exact gather_sound prior{b} refs{b} ag refsOK{b}\n  have og := check_sound seed{b} prog{b} out{b} sg checked{b}\n  intro w hw\n  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hw\n  exact og o ho\n")
frefs=[provider[j] for j,_ in os];assert [banks[x][y] for x,y in frefs]==[w for _,w in os]
names=["ws"]+[f"outWords{i}" for i in range(len(blocks))]
src.append(f"\ndef finalBanks : List (List Nat) := [{', '.join(names)}]\ndef finalRefs : List (Nat × Nat) := {fmt(frefs,pairs)}\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem finalMatch : os.map Prod.snd = gather finalBanks finalRefs := by decide +kernel\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem finalOK : indexOK finalBanks finalRefs = true := by decide +kernel\ntheorem allOutputsGood (f : Nat → Bool) (rg : ∀ w ∈ ws, Sat f (val w)) : ∀ o ∈ os, Sat f (val o.2) := by\n"+build_allgood("finalBanks",len(blocks))+"  intro o ho\n  have h : o.2 ∈ os.map Prod.snd := List.mem_map.mpr ⟨o,ho,rfl⟩\n  rw [finalMatch] at h\n  exact gather_sound finalBanks finalRefs ag finalOK _ h\n")
s=s[:tsmatch.start()]+s[tsmatch.end():]
old="set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\ntheorem checked : check ws ts os = true := by decide +kernel"
assert s.count(old)==1;s=s.replace(old,"".join(src));pat=r"have hs := Q7Rup\.check_sound ws ts os \(seedGood f hr( hi)?\) checked"
s,n=re.subn(pat,lambda m:"have hs := allOutputsGood f (seedGood f hr"+(m[1]or"")+")",s);assert n==1
assert len(s.encode())<=524288
print(json.dumps({"source":s,"stats":stats,"sha":hashlib.sha256(s.encode()).hexdigest(),"bytes":len(s.encode()),"rows":len(rows),"hints":sum(len(rr)for _,rr in rows),"out":len(os)}))