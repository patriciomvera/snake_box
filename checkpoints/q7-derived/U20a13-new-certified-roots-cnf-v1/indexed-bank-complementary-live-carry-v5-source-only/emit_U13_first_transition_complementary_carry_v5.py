#!/usr/bin/env python3
"""One genuine complementary reduction and two source-only children using exact archived RUP and sparse carries."""
import pathlib,re,json,hashlib,math
# Reuse exact externally replayed slot liveness, no solver/Lean.
exec(pathlib.Path('evaluate_U13_live_carry_v5.py').read_text().split('out=pathlib.Path(\'U13-live-carry-v5-feasibility.json\')')[0])
assert len(live)==1701 and sum(len(x[2])for x in livebacks)==1333
src=max(pathlib.Path('U13-indexed-bank-complete-source-v1/proofs').glob('*.lean'),key=lambda x:len(x.name));v3=src.read_text();T=src.stem;P=T.removesuffix('.H1');R=T+'.R1';ns=lambda x:'OMA.R_'+x.replace('.','_');N=ns(R);PN=ns(P)
par=pathlib.Path('U13-indexed-bank-complete-source-v1/reductions')/(P+'.lean');ps=par.read_text();h1=re.search(r'def H1 : Prop :=\n(.*?)\ndef H2',ps,re.S)[1]
base,tail=h1.rsplit(' → ∀ i<3296, ',1)
# Exact parity tag: inherited input-index, or genuinely new final slot.
tags=[2*idx[i] if i in idx else 2*slots[i]+1 for i in outids]
assert len(tags)==3296 and all(0<=x<32768 for x in tags)
assert sum(x%2==0 for x in tags)==2246 and sum(x%2==1 for x in tags)==1050
pages=[tags[j:j+64]for j in range(0,len(tags),64)]
vals=[sum(x<<(15*j)for j,x in enumerate(pg))for pg in pages]
assert [(vals[i//64]>>(15*(i%64)))&32767 for i in range(len(tags))]==tags
def token_branch(a,b):
 if b-a==1:return hex(vals[a])
 m=(a+b)//2;return f'(if page<{m} then {token_branch(a,m)} else {token_branch(m,b)})'
outref=f'fun i : Nat => let page:=i/64; let w : Nat := if page<{len(pages)} then {token_branch(0,len(pages))} else 0; (w >>> (15*(i%64))) &&& 32767'
assert all(data[outids[j]]==(data[inids[t//2]] if t%2==0 else data[outids[j]]) for j,t in enumerate(tags))
refExpr='(Classical.choose u13TaggedBank) i % 2'
red=f'import OMAReductions.R_{P.replace(".","_")}\nimport Mathlib\nnamespace {N}\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem u13TaggedBank : ∃ v : Nat → Nat, v = ({outref}) := ⟨_,rfl⟩\ndef H1 : Prop := {base} → ∀ i<3296, {refExpr} = 0 → {tail}\ndef H2 : Prop := {base} → ∀ i<3296, {refExpr} ≠ 0 → {tail}\ntheorem main : H1 → H2 → {PN}.H1 := by\n  intro h1 h2 f hf i hi\n  by_cases e : {refExpr} = 0\n  · exact h1 f hf i hi e\n  · exact h2 f hf i hi e\nend {N}\n'
options='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
bankdef=re.search(r'def bankIn : Nat → Nat := .*?(?=\ndef seedValue)',v3,re.S)[0]
wanted=re.search(r'^noncomputable def wantedMask .*$',v3,re.M)[0]
targetBank=re.search(r'Classical.choose ([^)]*u13Bank1738)',wanted)[1]
outdefs=f'def outRef : Nat → Nat := {outref}\ntheorem outRefEq : outRef = Classical.choose {N}.u13TaggedBank := (Classical.choose_spec {N}.u13TaggedBank).symm\n{wanted}\n'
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
cond=lambda x:f'outRef ({x})%2=0 → outRef ({x})/2<3492 ∧ wantedMask ({x})=bankIn (outRef ({x})/2)'
pages,dispatch=page_dispatch('inh',3296,lambda j,n:f'theorem inhPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {targetBank}]\n  decide +kernel')
inherit=head+'namespace U13Inherited\n'+bankdef+'\n'+outdefs+pages+'\n'+options+f'theorem inhEq (i : Nat) (hi : i<3296) : {cond("i")} := by\n'+dispatch+'\nend U13Inherited\n'+options+f'theorem OMA.solution : {N}.H1 := by\n  intro f h i hi e\n  have ee : U13Inherited.outRef i%2=0 := by rwa [U13Inherited.outRefEq]\n  obtain ⟨b,q⟩ := U13Inherited.inhEq i hi ee\n  change ∃ k, (U13Inherited.wantedMask i).testBit k = true ∧ f (k/2) = (k%2 == 0)\n  rw [q,U13Inherited.bankInEq]\n  exact h _ b\n'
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
bitmap=sum(1<<i for i in live);assert bitmap.bit_count()==1701
needle='def seedValue (i : Nat) : Nat := bankIn (if i<3492 then i else 0)'
assert needle in new
new=new.replace(needle,f'def seedNeed : Nat := {hex(bitmap)}\ndef seedValue (i : Nat) : Nat := bankIn (if i<3492 then if seedNeed.testBit i then i else 0 else 0)')
old='      split\n      · exact h _ (by assumption)\n      · exact h 0 (by decide)'
assert new.count(old)==1
new=new.replace(old,'      split\n      · split\n        · exact h _ (by assumption)\n        · exact h 0 (by decide)\n      · exact h 0 (by decide)',1)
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
# Route new output index to slot and prove only those exact final IDs. Sentinel 3296 for non-new slots.
nx=[3296]*nextslot
for i in newids:
 q=slots[i];assert nx[q]==3296;nx[q]=outids.index(i)
assert sum(j<3296 for j in nx)==1050
pags=[nx[j:j+64]for j in range(0,len(nx),64)];vals=[sum(i<<(12*j)for j,i in enumerate(pg))for pg in pags]
assert [((vals[i//64]>>(12*(i%64)))&4095)for i in range(len(nx))]==nx
def rec(a,b):
 if b-a==1:return hex(vals[a])
 m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
newAt=f'def newAt (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(pags)} then {rec(0,len(pags))} else 0; if i<{nextslot} then (w >>> (12*(i%64))) &&& 4095 else 3296\n'
new+=outdefs+newAt
route=lambda x:f'outRef ({x})%2≠0 → outRef ({x})/2<{nextslot} ∧ newAt (outRef ({x})/2)=({x})'
pages,dispatch=page_dispatch('newRoute',3296,lambda j,n:f'theorem newRoutePg{j} : ∀ k : Fin {n}, {route(str(j)+"+k.val")} := by decide +kernel')
new+=pages+'\n'+options+f'theorem newRoute (i : Nat) (hi : i<3296) : {route("i")} := by\n'+dispatch+'\n'
eq=lambda x:f'newAt ({x})<3296 → wantedMask (newAt ({x}))=get4 s21 ({x})'
pages,dispatch=page_dispatch('new',nextslot,lambda j,n:f'theorem newPg{j} : ∀ k : Fin {n}, {eq(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {targetBank}]\n  decide +kernel')
new+=pages+'\n'+options+f'theorem newEq (i : Nat) (hi : i<{nextslot}) : {eq("i")} := by\n'+dispatch+'\n'
core='  have g0 := seedInit f h\n'+''.join(f'  have g{j} := Q7RupNew.checkedCarry 6 s{j-1} g{j-1} p{j} a{j} ok{j}\n'for j in range(1,22))
new+='end U13CarryPilot\n'+options+f'theorem OMA.solution : {N}.H2 := by\n  open U13CarryPilot in\n  intro f h i hi e\n'
# Avoid local open-in tactic syntax by namespace opening scoped at command boundary.
new=new.replace('  open U13CarryPilot in\n  intro','  intro')
# qualify namespace by opening before theorem
new=new.replace('end U13CarryPilot\n'+options+'theorem OMA.solution','end U13CarryPilot\nopen U13CarryPilot\n'+options+'theorem OMA.solution')
new+=core+'''  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := newRoute i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
'''
d=pathlib.Path('U13-first-transition-complementary-carry-v5');(d/'proofs').mkdir(parents=True,exist_ok=True);(d/'reductions').mkdir(exist_ok=True)
files={f'reductions/{R}.lean':red,f'proofs/{R}.H1.lean':inherit,f'proofs/{R}.H2.lean':new}
for f,s in files.items():(d/f).write_text(s)
meta=dict(status='SOURCE_ONLY_UNTESTED_FULL_KERNEL',outerTarget=T,exact21PackedProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(programs).encode()).hexdigest(),requiredSeedRows=len(live),carryRows=sum(len(z[2])for z in livebacks),inherited=len(inherit) if False else 2246,new=1050,independentForwardReplayExact=True,files={f:dict(bytes=len(s.encode()),sha=hashlib.sha256(s.encode()).hexdigest())for f,s in files.items()})
(d/'SOURCE-AUDIT.json').write_text(json.dumps(meta,indent=2)+'\n');(d/'carry-helper.leanfrag').write_text(helper);print(meta)
assert all(len(s.encode())<=524288 for s in files.values())
