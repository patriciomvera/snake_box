from pathlib import Path
import json,re,hashlib
x=json.loads(Path('oldstore7-exact-recovery.json').read_text());rules=json.load(open('descriptors/R7-descriptors.json'))
# Use the exact v2 header from the real pinned Mathlib gate, without the gate's rowsSound helper or #print.
header=Path('mathlib-fixed-v2/MathlibHeaderGate.lean').read_text().split('namespace C6Projection\nopen Wedge Higher Higher.Glued Higher.Six\nabbrev Row :=',1)[0]
assert header.startswith('import Mathlib\n')
header=header.replace('import Mathlib\n','import Lean\n',1).replace('Replay.readBits 40','Replay.readBits 16')+Path('rows-oldstore.lean').read_text()
def mask(xs):return sum(1<<(2*abs(x)+(x<0))for x in set(xs))
def bits(v):return [i for i in range(v.bit_length())if v>>i&1]
def nestor(xs):return xs[0] if len(xs)==1 else xs[0]+' ||| ('+nestor(xs[1:])+')'
def bitFalse(v,known,indent):
 a=['intro k hk']
 inds=bits(v)
 if not inds:
  a.append('simp at hk')
 else:
  cn=hex(v);expr=nestor([f'(2^{i})'for i in inds]);a.append(f'change ({cn} : Nat).testBit k = true at hk')
  a.append(f'rw [show ({cn} : Nat) = {expr} by decide +kernel] at hk')
  a.append('simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk')
  names=sorted({i//2 for i in inds})
  assert all(q in known for q in names)
  a.append('rcases hk with '+'|'.join('rfl'for _ in inds)+' <;> simp ['+','.join('m'+str(q)for q in names)+']')
 return '\n'.join(indent+l for l in a)
opts='set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n'
s=['namespace C6R7OldProjected',f'def cut : Nat := {hex(int(x["fullCut"]))}']
for j,u in enumerate(x['units']):
 rr=u['root'];bit=2*abs(u['lit'])+(u['lit']<0)
 s.append(f'private def unitRule{j} : DonorSeed.Rule := {rules[rr-1]}')
 s.append(opts+f'private theorem unitGood{j} : DonorSeed.Rule.good C6Projection.root unitRule{j} := by decide +kernel')
 s.append(opts+f'private theorem unitPrune{j} : C6Projection.prune unitRule{j}.val {hex(int(u["cut"]))} = 2^{bit} := by decide +kernel')
rows=list(zip(x['rootIds'],x['rootWords']));rr=[]
for i in range(0,len(rows),32):
 idx=i//32;rn=f'rows{idx}';rr.append(rn)
 s.append(f'private def {rn} : List C6Projection.Row := ['+',\n'.join(f'({rules[r-1]}, {w})'for r,w in rows[i:i+32])+']')
 s.append(opts+f'private theorem {rn}OK : C6Projection.checkRows cut {rn} = true := by decide +kernel')
def tree(xs):
 if len(xs)==1:return xs[0],xs[0]+'OK'
 a,pa=tree(xs[:len(xs)//2]);b,pb=tree(xs[len(xs)//2:]);return '('+a+' ++ '+b+')',f'(C6Projection.checkJoin cut {a} {b} {pa} {pb})'
rrExpr,rrProof=tree(rr)
s.append('private def rows : List C6Projection.Row := '+rrExpr)
s.append(opts+'private theorem rowsOK : C6Projection.checkRows cut rows = true := '+rrProof)
s.append('private def rootWords : List Nat := ['+','.join(x['rootWords'])+']')
s.append(opts+'private theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel')
s.append('private def store : Replay.Store := C6Projection.mkStore 10 rootWords')
s.append('private def prog : ReplayFast.Prog := '+x['program'])
s.append('set_option maxRecDepth 524288 in\nset_option maxHeartbeats 2000000000 in\n'+'''private theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  rw [rowsWords] at r
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 10 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 15 good prog cert
  simp at hi
end C6R7OldProjected
open C6R7OldProjected
''')
body=['  intro z w d h','  obtain ⟨w\',d\',hs,hc,sub⟩ := C6Projection.sheetZ z w d h','  dsimp only','  intro m hm','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm','  rcases hm with rfl','  intro '+' '.join('h'+str(abs(q))for q in x['target'])]
known=set();model="Higher.Six.model (C6Projection.ofZ z) d' w'"
for q in x['target']:
 n=abs(q);known.add(n)
 if q>0:body.append(f"  have m{n} : {model} {n} = false := Bool.eq_false_iff.mpr (fun e => h{n} ((C6Projection.modelSeenZ z d' w' {n} (by decide)).mp e))")
 else:body.append(f"  have m{n} : {model} {n} = true := (C6Projection.modelSeenZ z d' w' {n} (by decide)).mpr h{n}")
for j,u in enumerate(x['units']):
 n=abs(u['lit']);v='true'if u['lit']>0 else'false';cut=int(u['cut'])
 body.append(f'  have u{j} : Replay.Sat ({model}) (C6Projection.prune unitRule{j}.val {hex(cut)}) := by')
 body.append(f'    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule{j} unitGood{j})')
 body.append(bitFalse(cut,known,'    '))
 body.append(f'  rw [unitPrune{j}] at u{j}')
 body.append(f'  have m{n} : {model} {n} = {v} := by simpa using C6Projection.satPow u{j}')
 known.add(n)
body.append('  apply C6R7OldProjected.close hs hc sub')
body.append(bitFalse(int(x['fullCut']),known,'  '))
body='\n'.join(body)+'\n'
oldstock=Path('projected-H1-part2-stock.lean').read_text();stmt=oldstock.split('theorem exactProjectedH1Part2 : ',1)[1].split(' := by\n',1)[0]
oldofficial=Path('projected-H1-part2-official.lean').read_text();tar=oldofficial.split('theorem OMA.solution : ',1)[1].split(' := by\n',1)[0];parent=tar.rsplit('.H',1)[0]
base=header+'\n'+'\n'.join(s)+'\n'
finalopts='set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\n'
stock=base+finalopts+'theorem exactOldStore7Part2 : '+stmt+' := by\n'+body+'\n#print axioms exactOldStore7Part2\n'
official='import OMAReductions.'+parent.removeprefix('OMA.')+'\nimport Mathlib\n'+base.removeprefix('import Lean\n')+finalopts+'theorem OMA.solution : '+tar+' := by\n'+body
Path('oldstore7-stock.lean').write_text(stock);Path('oldstore7-official.lean').write_text(official)
print('stock',len(stock.encode()),'official',len(official.encode()),hashlib.sha256(official.encode()).hexdigest())
assert len(official.encode())<=524288
