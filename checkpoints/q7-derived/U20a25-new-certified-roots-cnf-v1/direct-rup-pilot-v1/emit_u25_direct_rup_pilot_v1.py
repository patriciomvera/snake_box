#!/usr/bin/env python3
"""Emit the genuine six-occupancy direct-RUP terminal, from exact projected NEW certificate."""
import pathlib,json,hashlib,re
p=pathlib.Path("U25-direct-rup-projected-pilot-v1")
manifest=json.loads((p/"manifest.json").read_text())
assert manifest["assign"]==[-76,-112,-48,-67,-96,-32] and manifest["root_count"]==908
roots=json.loads((p/"roots.json").read_text());steps=json.loads((p/"steps.json").read_text())
terms={x["id"]:x["term"] for x in map(json.loads,(p/"proof-terms.jsonl").read_text().splitlines())}
assert len(terms)==len(roots)==908 and set(terms)=={x["id"] for x in roots}
TARGET="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1";pm="R_"+TARGET.rsplit(".H",1)[0].replace(".","_")
header=(p/"header.leanfrag").read_text()
header=re.sub(r"^import OMAReductions\.[^\n]+","import OMAReductions."+pm,header,count=1)
engine=(p/"engine.leanfrag").read_text()
def balanced(a):
    if len(a)==1:return a[0]
    return (balanced(a[::2]),balanced(a[1::2]))
def seed(t):
    if isinstance(t,tuple):return "(.fork "+seed(t[0])+" "+seed(t[1])+")"
    return "(leaf "+hex(t["packed"])+")"
def proof(t):
    if isinstance(t,tuple):return "⟨"+proof(t[0])+","+proof(t[1])+"⟩"
    return "(Q7RupNew.strip_sound "+terms[t["id"]]+" bad)"
tree=balanced(roots);defs=[];badmask=manifest["false_mask"]
BASE="[0,20,40,48,25]";PAIRS="[(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)]"
def bind(t,tag,depth):
    if depth==0 or not isinstance(t,tuple):
        name="b"+tag;st="st"+tag
        defs.append(f"private def {st} : Store := {seed(t)}")
        defs.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem {name} {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p)
    (sub : {BASE} ⊆ d) (fit : Fit {BASE} {PAIRS} d)
    (bad : Q7RupNew.Bad (plus t p d) {badmask}) : Claims (plus t p d) {st} :=
  {proof(t)}""")
        return st,f"({name} h ori sub fit bad)"
    ls,lp=bind(t[0],tag+"L",depth-1);rs,rp=bind(t[1],tag+"R",depth-1)
    return f"(.fork {ls} {rs})",f"⟨{lp},{rp}⟩"
sd,pc=bind(tree,"",5)
out=[header,engine,"namespace Q7.VReach.U20a25RupPilot","open CertV Q7.Orbit001247 Replay","def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)",*defs,f"def s0 : Store := {sd}",
f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p)
    (sub : {BASE} ⊆ d) (fit : Fit {BASE} {PAIRS} d)
    (bad : Q7RupNew.Bad (plus t p d) {badmask}) : Claims (plus t p d) s0 :=
  {pc}""",
"set_option maxRecDepth 65536 in","private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0"]
# Chunk by actual hint count; each result is checked by the unchanged kernel.
chunks=[];curr=[];n=0
for t in steps:
    if curr and n+t["count"]>800:
        chunks.append(curr);curr=[];n=0
    curr.append(t);n+=t["count"]
if curr:chunks.append(curr)
prev="s0_4"
for i,a in enumerate(chunks,1):
    data=",\n".join(f"⟨{t['slot']},{hex(t['word'])},{t['count']},{hex(t['code'])}⟩" for t in a)
    out.append(f"private def program{i} : List Q7RupNew.Step := [\n{data}]")
    out.append(f"set_option maxRecDepth 65536 in\nprivate def s{i}_4 : ReplayFast.Store4 := (Q7RupNew.run 5 {prev} program{i}).2")
    out.append(f"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\nprivate theorem ok{i} : (Q7RupNew.run 5 {prev} program{i}).1 = true := by rfl")
    prev=f"s{i}_4"
out.append("set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in")
out.append("theorem last (f : Nat → Bool) (h : Claims f s0) : Replay.Sat f 0 := by")
out.append("  have g0 := ReplayFast.good4_fromStore2 (Replay.init h)")
prev="s0_4"
for i in range(1,len(chunks)+1):
    out.append(f"  have g{i} := Q7RupNew.run_good 5 {prev} g{i-1} program{i} ok{i}")
    prev=f"s{i}_4"
out.append(f"  have fin : ReplayFast.get4 {prev} {manifest['final_slot']} = 0 := by rfl")
out.append(f"  have done := g{len(chunks)} {manifest['final_slot']}")
out.append("  rw [fin] at done\n  exact done")
out.extend(["end Q7.VReach.U20a25RupPilot","open CertV Q7.Orbit001247 Q7.VReach",
"set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in",
f"theorem OMA.solution : OMA.{pm}.H1 := by",
"  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5",
f"""  have incl : {BASE} ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ {BASE} by decide) hx))⟩
  have fit : Fit {BASE} {PAIRS} d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(12,26),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,37),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,38),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,60),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(26,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(31,47),by decide,fun _ => Iff.rfl⟩"""])
for j,v0 in enumerate(manifest["assign"]):
    assert v0<0
    v=-v0;x=(v-1)%64;s=(v-1)//64;op="=" if s==0 else "≠"
    out.append(f"""  have b{v} : plus l z d {v} = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d {v} = true ↔ (∃ i : Fin 52, (z i).2.val={x} ∧ (z i).1{op}(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot {x} {s}) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j{j}.mp) (eq.mp a))""")
out.append("  have bad0 : Q7RupNew.Bad (plus l z d) 0 := by intro i hi; simp at hi")
for j,v in enumerate(manifest["assign"],1):
    out.append(f"  have bad{j} := Q7RupNew.bad_extend bad{j-1} (k := {2*(-v)+1}) b{-v}")
out.append(f"  have bad : Q7RupNew.Bad (plus l z d) {badmask} := bad6")
out.append("  have c0 := U20a25RupPilot.link hp orient incl fit bad")
out.append("  exact Replay.refute (U20a25RupPilot.last (plus l z d) c0)")
src="\n".join(out)+"\n"
target=pathlib.Path("U25-genuine-static-v1/proofs")/(TARGET+".lean")
target.parent.mkdir(exist_ok=True);target.open("x",encoding="utf-8",newline="\n").write(src)
b=src.encode();m=dict(target=TARGET,sourceBytes=len(b),sourceSHA=hashlib.sha256(b).hexdigest(),chunks=len(chunks),maxHints=max(sum(t["count"] for t in c) for c in chunks),admissibleSize=len(b)<=524288)
print(json.dumps(m))
