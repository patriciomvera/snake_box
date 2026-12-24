from donor17 import *
import ast
math='import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\n'
base='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1'
ns=base+'_H3_R1'
d=ast.literal_eval(r('Donors').split('def donors : List Nat := ')[1].splitlines()[0])
def c(f):return r('C2/'+f)
T,X=[ast.literal_eval(line.split(':= ')[1]) for line in c('Choices2').splitlines()[2:4]]
lit=[clean(c('Lit2_%02d'%i)) for i in range(len(T))]
w={h:sum(len(lit[i]) for i,x in enumerate(T) if x[0]==h) for h in d}
A,B=[],[]
for h in sorted(d,key=lambda h:-w[h]):min([A,B],key=lambda t:sum(map(w.get,t))).append(h)
pre="""  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
"""
iso="""    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a"""
zero='(∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0)'
stat=[pre+'  '+n+zero+' →\n  ∃ h ∈ ('+str(A+B)+' : List Nat), ∃ f : (Fin 6 → Bool) → Nat,\n'+iso for n in ('','¬ ')]
for hosts in [A,B]:
 stat.append(pre+'''  ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ 23) ∨ (j.val+1=i.val ∧ j.val ≠ 23)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = 23) ∨ (i.val = 27 ∧ j.val = 23+1)) →
  ¬ ∃ h ∈ ('''+str(hosts)+''' : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
'''+iso)
header='namespace '+ns+'\n'+''.join(f'def H{i} : Prop :=\n{s}\n' for i,s in enumerate(stat,1))
P('Hyp.lean').write_text(math+header+'end '+ns+'\n')
for i,hosts in enumerate([A,B],3):
 idx=[j for j,t in enumerate(T) if t[0] in hosts]
 z=clean(r('Kernel'))+clean(r('Sound'))+clean(r('Reframe'))
 z+=clean(r('QDefs').split('def q ')[0]+'end Q6TwoAxis.Pair26\nend')
 z+=clean(r('Class').split('def embed')[0]+'def ends : List (Fin 28) := [0,13,14,27]\nend Q6TwoAxis.Pair26\nend')
 z+='namespace Cert26\n'+r('Donors').splitlines()[2]+'\ndef donors : List Nat := '+str(hosts)+'\nend Cert26\n'
 z+=clean(c('Menu'))+clean(c('Light2'))
 z+=clean(c('Choices2').replace(str(T),str([T[j] for j in idx])).replace(c('Choices2').splitlines()[3].split(':= ')[1],str([x for x in X if x[0] in hosts])))
 assert str(T) in c('Choices2')
 classified='(cl : ∃ h ∈ donors, ∃ f, Iso f ∧ ∀ a, h.testBit (f a) = true ↔ ∃ i, z i = a)'
 z+=clean(c('PinMap').replace('    (z : X) (hz : ordered 13 z) :','    (z : X) (hz : ordered 13 z) '+classified+' :').replace('classify13 z hz','cl'))
 z+=clean(c('Scene2').replace('(meet : ∀ i j, z i = y j ↔ touch b i j) : False','(meet : ∀ i j, z i = y j ↔ touch b i j) '+classified+' : False').replace('menu (by decide +kernel) z hz','menu (by decide +kernel) z hz cl'))
 P(f'L{i}.lean').write_text('import Hyp\n'+z+'#print axioms Q6TwoAxis.Pair26.scene\n')
 end='''open Q6TwoAxis.Pair26 Cert26.L2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : '''+ns+f'''.H{i} := by
  intro z inj link y hy ey meet ex
  obtain ⟨h,u,f,b,j,l,e⟩ := ex
  refine scene ?_ 23 (by decide) rfl z ⟨inj,link⟩ y hy ey meet ⟨h,u,f,⟨b,j,l⟩,e⟩
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with '''+'|'.join('rfl' for _ in idx)+'\n'+''.join(f'  · exact fun g f => Lit2_{j:02d} g f\n' for j in idx)
 P(f'Leaf{i}.lean').write_text('import OMAReductions.'+ns[4:]+'\nimport Mathlib\n'+z+''.join(lit[j] for j in idx)+end)
 print(i,len(idx),P(f'Leaf{i}.lean').stat().st_size)
target=c('Final2').split('private def target2 : Prop :=')[1].split('theorem public2')[0]
s=c('Final2').split('target2 := by\n')[1].split('  refine scene')[0]
s=s[:s.index('  change segment')]+'''  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let seq := fun i j : Fin 28 => (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)
'''+s[s.index('  let z'):]
s=s.replace('ordered 13 z','Function.Injective z ∧ ∀ i j, edge (z i) (z j) ↔ seq i j').replace('edge6','edge').replace('Pair26.seq','seq').replace('seq 13','seq')
s=s.replace('  intro a b','  intro h0 hp left right a b')
s+='''  have ey : ∀ i j, edge (m i) (m j) ↔
      (i.val+1=j.val ∧ i.val ≠ 23) ∨ (j.val+1=i.val ∧ j.val ≠ 23) := by
    intro i j
    rw [hm.2]; omega
  have meet : ∀ i j, z i = m j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = 23) ∨ (i.val = 27 ∧ j.val = 23+1) := by
    intro i j
    unfold z
    split
    · rw [lm]; dsimp; omega
    · rw [eq_comm,mr]; dsimp; omega
  have ex := Classical.byCases (p := '''+zero+''') (h0 z hz.1 hz.2) (hp z hz.1 hz.2)
  obtain ⟨h,u,f,t⟩ := ex
  change h ∈ ('''+str(A)+''' : List Nat) ++ '''+str(B)+''' at u
  rcases List.mem_append.mp u with e|e
  · exact left z hz.1 hz.2 m hm.1 ey meet ⟨h,e,f,t⟩
  · exact right z hz.1 hz.2 m hm.1 ey meet ⟨h,e,f,t⟩
'''
s=s.replace('  let seq :=', ''.join(f'  change Function.Injective {v} ∧ ∀ i j, edge ({v} i) ({v} j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val at h{v}\n' for v in 'lrm')+'  let seq :=')
bridge=header+'theorem main : H1 → H2 → H3 → H4 → '+base+'.H3 := by\n'+s+'end '+ns+'\n'
P('Bridge.lean').write_text('import OMAReductions.'+base[4:]+'\nimport Mathlib\n'+bridge)
P('TestBridge.lean').write_text(math+'def '+base+'.H3 : Prop :='+target+bridge+'#print axioms '+ns+'.main\n')
