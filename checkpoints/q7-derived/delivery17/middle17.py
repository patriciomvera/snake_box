from pathlib import Path as P
import re
base='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1'
ns=base+'_H2_R1'
def r(f):return P(('../halves/' if f=='Common13' else '')+f+'.lean').read_text()
def clean(s):return re.sub(r'^(?:import |#print |#check ).*\n','',s,flags=re.M).strip()+'\n'
def pack(lst):return ''.join(clean(r(i)) for i in lst.split())
D=P(__import__('os').environ['MID_OUT']);D.mkdir(exist_ok=True)
math='import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\n'
def write(k,s): (D/(k+'.lean')).write_text(s)
head=lambda n:'import OMAReductions.'+n[4:]+'\nimport Mathlib\n'
pre="""  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
"""
iso="""  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a"""
target=r('Close').split('private def target2 : Prop :=')[1].split('theorem middle26')[0]
header='namespace '+ns+'\ndef H1 : Prop :=\n'+pre+iso+'\ndef H2 : Prop :=\n  (\n'+pre+iso+') →'+target
bridge=header+'theorem main : H1 → H2 → '+base+'.H2 := fun a b => b a\nend '+ns+'\n'
write('Bridge',head(base)+bridge)
write('Base',math+'def '+base+'.H2 : Prop :='+target+bridge+'#print axioms '+ns+'.main\n')
cls=ns+'.H1'
s=pack('Common13 QDefs QBase Kernel Sound Light Side')+clean(r('Frame').split('def embed')[0]+'end Q6TwoAxis.Pair26\nend')+pack('Pins')
s+=clean(r('Scene')).replace('(cap : Cap)','(cl : '+cls+')').replace('  obtain ⟨f,hf,hm⟩ := classify26 cap z hz','  obtain ⟨f,bd,inj,lk,hm⟩ := cl z hz.1 hz.2\n  have hf : Iso f := ⟨bd,inj,lk⟩')
ending=clean(r('Close')[r('Close').index('open Q6TwoAxis Q6TwoAxis.Pair26 Cert26.L'):])
ending=ending[:ending.index('private def')]+f'theorem OMA.solution : {ns}.H2 := by\n  intro cl edge ord a b c'+ending.split('  intro a b c')[1].replace('scene (from_cap hc)','scene cl')
lit=pack(' '.join(m for m in rorder if m.startswith('LitM'))) if False else pack(' '.join(m for m in P('order.txt').read_text().split() if m.startswith('LitM')))
write('End',head(ns)+s+lit+ending)
write('LocalScene','import Base\n'+s+'#print axioms Q6TwoAxis.Pair26.scene\n')
write('Big','import LocalScene\n'+pack('LitM0'))
print('endpoint',len((head(ns)+s+lit+ending).encode()),'conditional chars',len(cls+target))
