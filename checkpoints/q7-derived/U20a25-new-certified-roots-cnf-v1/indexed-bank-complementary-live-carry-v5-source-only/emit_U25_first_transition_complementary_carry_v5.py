#!/usr/bin/env python3
"""One genuine complementary reduction and two source-only children using exact archived RUP and sparse carries."""
import pathlib,re,json,hashlib,math
# Reuse exact externally replayed slot liveness, no solver/Lean.
exec(pathlib.Path('evaluate_U25_live_carry_v5.py').read_text().split('out=pathlib.Path(\'U25-live-carry-v5-feasibility.json\')')[0])
assert len(live)==1776 and sum(len(x[2])for x in livebacks)==1360
src=next(pathlib.Path('U25-first-transition-tagged-v3/proofs').glob('*.lean'));v3=src.read_text();T=src.stem;P=T.removesuffix('.H1');R=T+'.R1';ns=lambda x:'OMA.R_'+x.replace('.','_');N=ns(R);PN=ns(P)
par=pathlib.Path('U25-indexed-bank-prototype-v1/reductions')/(P+'.lean');ps=par.read_text();h1=re.search(r'def H1 : Prop :=\n(.*?)\ndef H2',ps,re.S)[1]
base,tail=h1.rsplit(' → ∀ i<3091, ',1)
outref=re.search(r'^def outRef : Nat → Nat := (.*)$',v3,re.M)[1]
refExpr='(Classical.choose u25TaggedBank) i % 2'
red=f'import OMAReductions.R_{P.replace(".","_")}\nimport Mathlib\nnamespace {N}\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem u25TaggedBank : ∃ v : Nat → Nat, v = ({outref}) := ⟨_,rfl⟩\ndef H1 : Prop := {base} → ∀ i<3091, {refExpr} = 0 → {tail}\ndef H2 : Prop := {base} → ∀ i<3091, {refExpr} ≠ 0 → {tail}\ntheorem main : H1 → H2 → {PN}.H1 := by\n  intro h1 h2 f hf i hi\n  by_cases e : {refExpr} = 0\n  · exact h1 f hf i hi e\n  · exact h2 f hf i hi e\nend {N}\n'
options='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
bankdef=re.search(r'def bankIn : Nat → Nat := .*?(?=\ndef seedValue)',v3,re.S)[0]
wanted=re.search(r'^noncomputable def wantedMask .*$',v3,re.M)[0]
targetBank=re.search(r'Classical.choose ([^)]*u25Bank1773)',wanted)[1]
outdefs=f'def outRef : Nat → Nat := {outref}\ntheorem outRefEq : outRef = Classical.choose {N}.u25TaggedBank := (Classical.choose_spec {N}.u25TaggedBank).symm\n{wanted}\n'
sat=re.search(r'^def Sat .*$',v3,re.M)[0]
def page_dispatch(prefix,count,decl):
 pages=[]
 for j in range(0,count,64):
  pages.append(options+decl(j,min(64,count-j)))
 def go(a,b,indent):
  if b-a==1:
   j=a*64;return [' '*indent+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*indent+f'rw [show {j}+(i-{j})=i by omega] at h',' '*indent+'exact h']
  m=(a+b)//2;l=go(a,m,indent+2);r=go(m,b,indent+2)
  return [' '*indent+f'by_cases hh{m} : i<{m*64}',' '*indent+'· '+l[0].lstrip(),*l[1:],' '*indent+'· '+r[0].lstrip(),*r[1:]]
 return '\n'.join(pages), '\n'.join(go(0,math.ceil(count/64),2))
head=f'import OMAReductions.R_{R.replace(".","_")}\nimport Mathlib\n'
# H inherited: no RUP engine or program, only direct input/output map.
cond=lambda x:f'outRef ({x})%2=0 → outRef ({x})/2<3259 ∧ wantedMask ({x})=bankIn (outRef ({x})/2)'
pages,dispatch=page_dispatch('inh',3091,lambda j,n:f'theorem inhPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {targetBank}]\n  decide +kernel')
inherit=head+'namespace U25Inherited\n'+bankdef+'\n'+outdefs+pages+'\n'+options+f'theorem inhEq (i : Nat) (hi : i<3091) : {cond("i")} := by\n'+dispatch+'\nend U25Inherited\n'+options+f'theorem OMA.solution : {N}.H1 := by\n  intro f h i hi e\n  have ee : U25Inherited.outRef i%2=0 := by rwa [U25Inherited.outRefEq]\n  obtain ⟨b,q⟩ := U25Inherited.inhEq i hi ee\n  change ∃ k, (U25Inherited.wantedMask i).testBit k = true ∧ f (k/2) = (k%2 == 0)\n  rw [q,U25Inherited.bankInEq]\n  exact h _ b\n'
# H new: RUP carry. Retain all21 programs verbatim; sparse seed selection and carry each exact changed live slot.
new=v3[:v3.index('def outRef : Nat → Nat :=')]
new=re.sub(r'^import OMAReductions\.R_.*$',head.splitlines()[0],new,count=1,flags=re.M)
# Generic soundness, analogous to proven C6 splice4 but exact RUP run additionally checks success Bool.
helper='''def fitsCarry (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i,w)::t => (get4 s i == val w) && fitsCarry s t

def carry (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i,w)::t => put4 depth (carry depth s t) i (val w)

def checkCarry (depth : Nat) (s : Store4) (ts : List Step) (a : List (Nat × Nat)) : Bool :=
  let z := run depth s ts
  z.1 && fitsCarry z.2 a

theorem carrySound {f : Nat → Bool} {depth : Nat} {s r : Store4}
    (hs : Good4 f s) (hr : Good4 f r) {a : List (Nat × Nat)}
    (ok : fitsCarry r a = true) : Good4 f (carry depth s a) := by
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i,w⟩
    simp only [fitsCarry, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact hr i

theorem checkedCarry {f : Nat → Bool} (depth : Nat) (s : Store4) (hs : Good4 f s)
    (ts : List Step) (a : List (Nat × Nat)) (ok : checkCarry depth s ts a = true) :
    Good4 f (carry depth s a) := by
  simp only [checkCarry, Bool.and_eq_true] at ok
  exact carrySound hs (run_good depth s hs ts ok.1) ok.2
'''
assert new.count('end Q7RupNew')==1;new=new.replace('end Q7RupNew',helper+'\nend Q7RupNew',1)
# exact sparse seed ref, default valid row0 for unneeded and padding slots. Never read an invalid row.
bitmap=sum(1<<i for i in live);assert bitmap.bit_count()==1776
needle='def seedValue (i : Nat) : Nat := bankIn (if i<3259 then i else 0)'
assert needle in new
new=new.replace(needle,f'def seedNeed : Nat := {hex(bitmap)}\ndef seedValue (i : Nat) : Nat := bankIn (if i<3259 then if seedNeed.testBit i then i else 0 else 0)')
old='  split\n  · exact h _ (by assumption)\n  · exact h 0 (by decide)'
assert new.count(old)==1
new=new.replace(old,'  split\n  · split\n    · exact h _ (by assumption)\n    · exact h 0 (by decide)\n  · exact h 0 (by decide)',1)
for j,(ch,(li,lo,keep))in enumerate(zip(chunks,livebacks),1):
 # exact packed clause words, same original Step program literals, only retained live changed writes.
 a='['+','.join(f'({i},{hex(sum(k<<(13*l)for l,k in enumerate(m)))})'for i,m in sorted(keep.items()))+']'
 old=f'def s{j} : Store4 := Q7RupNew.writes 6 s{j-1} p{j}'
 assert new.count(old)==1
 new=new.replace(old,f'def a{j} : List (Nat × Nat) := {a}\n{options}def s{j} : Store4 := Q7RupNew.carry 6 s{j-1} a{j}',1)
 old=f'theorem ok{j} : (Q7RupNew.run 6 s{j-1} p{j}).1 = true := by rfl'
 assert new.count(old)==1
 new=new.replace(old,f'theorem ok{j} : Q7RupNew.checkCarry 6 s{j-1} p{j} a{j} = true := by decide +kernel',1)
assert re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',new,re.S)==programs
# Route new output index to slot and prove only those exact final IDs. Sentinel 3091 for non-new slots.
nx=[3091]*nextslot
for i in newids:
 q=slots[i];assert nx[q]==3091;nx[q]=outids.index(i)
assert sum(j<3091 for j in nx)==1049
pags=[nx[j:j+64]for j in range(0,len(nx),64)];vals=[sum(i<<(12*j)for j,i in enumerate(pg))for pg in pags]
assert [((vals[i//64]>>(12*(i%64)))&4095)for i in range(len(nx))]==nx
def rec(a,b):
 if b-a==1:return hex(vals[a])
 m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
newAt=f'def newAt (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(pags)} then {rec(0,len(pags))} else 0; if i<{nextslot} then (w >>> (12*(i%64))) &&& 4095 else 3091\n'
new+=outdefs+newAt
route=lambda x:f'outRef ({x})%2≠0 → outRef ({x})/2<{nextslot} ∧ newAt (outRef ({x})/2)=({x})'
pages,dispatch=page_dispatch('newRoute',3091,lambda j,n:f'theorem newRoutePg{j} : ∀ k : Fin {n}, {route(str(j)+"+k.val")} := by decide +kernel')
new+=pages+'\n'+options+f'theorem newRoute (i : Nat) (hi : i<3091) : {route("i")} := by\n'+dispatch+'\n'
eq=lambda x:f'newAt ({x})<3091 → wantedMask (newAt ({x}))=get4 s21 ({x})'
pages,dispatch=page_dispatch('new',nextslot,lambda j,n:f'theorem newPg{j} : ∀ k : Fin {n}, {eq(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {targetBank}]\n  decide +kernel')
new+=pages+'\n'+options+f'theorem newEq (i : Nat) (hi : i<{nextslot}) : {eq("i")} := by\n'+dispatch+'\n'
core='  have g0 := seedInit f h\n'+''.join(f'  have g{j} := Q7RupNew.checkedCarry 6 s{j-1} g{j-1} p{j} a{j} ok{j}\n'for j in range(1,22))
new+='end U25CarryPilot\n'+options+f'theorem OMA.solution : {N}.H2 := by\n  open U25CarryPilot in\n  intro f h i hi e\n'
# Avoid local open-in tactic syntax by namespace opening scoped at command boundary.
new=new.replace('  open U25CarryPilot in\n  intro','  intro')
# qualify namespace by opening before theorem
new=new.replace('end U25CarryPilot\n'+options+'theorem OMA.solution','end U25CarryPilot\nopen U25CarryPilot\n'+options+'theorem OMA.solution')
new+=core+'''  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := newRoute i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
'''
d=pathlib.Path('U25-first-transition-complementary-carry-v5');(d/'proofs').mkdir(parents=True,exist_ok=True);(d/'reductions').mkdir(exist_ok=True)
files={f'reductions/{R}.lean':red,f'proofs/{R}.H1.lean':inherit,f'proofs/{R}.H2.lean':new}
for f,s in files.items():(d/f).write_text(s)
meta=dict(status='SOURCE_ONLY_UNTESTED_FULL_KERNEL',outerTarget=T,exact21PackedProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(programs).encode()).hexdigest(),requiredSeedRows=len(live),carryRows=sum(len(z[2])for z in livebacks),inherited=len(inherit) if False else 2042,new=1049,independentForwardReplayExact=True,files={f:dict(bytes=len(s.encode()),sha=hashlib.sha256(s.encode()).hexdigest())for f,s in files.items()})
(d/'SOURCE-AUDIT.json').write_text(json.dumps(meta,indent=2)+'\n');(d/'carry-helper.leanfrag').write_text(helper);print(meta)
assert all(len(s.encode())<=524288 for s in files.values())
