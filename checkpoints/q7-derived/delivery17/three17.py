from half17 import *
base=base[:-len('H1_R1_H2_R1')]+'H2_R1_H3_R1'
ns=base+'_H3_R1'
u=ns+'_H1_R1'
G=[[d[j] for j in J] for J in [(0,2,3,5,13),(1,6,8,11,12),(4,7,9,10,14)]]
assert sorted(sum(G,[]))==sorted(d)
def c(f):return r('C3/'+f)
T,X=[ast.literal_eval(line.split(':= ')[1]) for line in c('Choices3').splitlines()[2:4]]
lit=[clean(c('Lit3_%02d'%i)) for i in range(len(T))]
cl=stat[0].replace(zero+' →\n  ','').replace(str(A+B),str(sum(G,[])))
sub=[s.replace(str(A+B),str(sum(G,[]))) for s in stat[:2]]
stat=[cl]+[stat[2].replace(str(A),str(g)).replace('∀ y :','∀ b : Nat, 2 ≤ b → b < 23 → ∀ y :').replace('≠ 23','≠ b').replace('= 23','= b').replace('b < b','b < 23') for g in G]
header='namespace '+ns+'\n'+''.join(f'def H{i} : Prop :=\n{s}\n' for i,s in enumerate(stat,1))
out=P('three');out.mkdir(exist_ok=True)
(out/'Hyp3.lean').write_text(math+header+'end '+ns+'\n')
reduction='namespace '+u+'\n'+''.join(f'def H{i} : Prop :=\n{s}\n' for i,s in enumerate(sub,1))+'theorem main : H1 → H2 → '+ns+'.H1 := by\n  intro l r z j e\n  exact Classical.byCases (p := '+zero+') (l z j e) (r z j e)\nend '+u+'\n'
(out/'Sub.lean').write_text('import OMAReductions.'+ns[4:]+'\nimport Mathlib\n'+reduction)
for i in [1,2]:
 s=r(f'Leaf{i}').replace('R1_H1_R1_H2_R1_H3_R1','R1_H2_R1_H3_R1_H3_R1_H1_R1').replace(str(A+B),str(sum(G,[])))
 assert 'theorem OMA.solution : '+u+f'.H{i}' in s
 (out/f'Class{i}.lean').write_text(s)
light=P('/workspace/p24/half17.py').read_text().split('for i,hosts in enumerate([A,B],3):')[1].split('target=c(')[0]
light=light.replace('Light2','Light3').replace('Scene2','Scene3').replace('Choices2','Choices3').replace('Lit2_','Lit3_').replace('Cert26.L2','Cert26.L3').replace('touch b i j) ','touch b i j) (bx : b < 23) ').replace('intro z inj link y','intro z inj link b lo hi y').replace('scene ?_ 23 (by decide) rfl z ⟨inj,link⟩ y hy ey meet','scene ?_ b (by omega) z ⟨inj,link⟩ y hy ey meet hi').replace("'import Hyp\\n'","'import Hyp3\\n'").replace("P(f'L","P(f'three/L")
light=light.replace('h,u,f,b,j','h,u,f,bound,j').replace('⟨b,j,l⟩','⟨bound,j,l⟩')
exec('for i,hosts in enumerate(G,2):'+light)
target=c('Final3').split('private def target3 : Prop :=')[1].split('theorem public3')[0]
s=c('Final3').split('target3 := by\n')[1].split('#print')[0]
s=s.replace('  intro s q','  intro classif left mid right s q').replace('  subst a c','''  subst a c
  let edge6 := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let seq := fun i j : Fin 28 => (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)
  let along := fun i j : Fin 24 => (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
  let touch := fun (i : Fin 28) (j : Fin 24) => (i.val = 13 ∧ j.val = 0) ∨ (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)''')
s=s.replace('ordered 13 (q ∘ p)','Function.Injective (q ∘ p) ∧ ∀ i j, edge6 ((q ∘ p) i) ((q ∘ p) j) ↔ seq i j').replace('Pair26.seq','seq')
s=s.replace('  refine scene cuts b (by omega) _ heavy (q ∘ t) ?_ ?_ ?_ (by omega)','''  suffices light : Function.Injective (q ∘ t) ∧ (∀ i j, edge6 ((q ∘ t) i) ((q ∘ t) j) ↔ along i j) ∧
      (∀ i j, (q ∘ p) i = (q ∘ t) j ↔ touch i j) by
    obtain ⟨h,e,f,g⟩ := classif _ heavy.1 heavy.2
    change h ∈ ('''+str(G[0])+''' : List Nat) ++ '''+str(G[1])+''' ++ '''+str(G[2])+''' at e
    rw [List.mem_append,List.mem_append] at e
    rcases e with (e|e)|e
''' + ''.join(f'    · exact {k} _ heavy.1 heavy.2 b lo (by omega) _ light.1 light.2.1 light.2.2 ⟨h,e,f,g⟩\n' for k in ['left','mid','right'])+'''  refine ⟨?_,?_,?_⟩''')
bridge=header+'theorem main : H1 → H2 → H3 → H4 → '+base+'.H3 := by\n'+s+'end '+ns+'\n'
(out/'Bridge.lean').write_text('import OMAReductions.'+base[4:]+'\nimport Mathlib\n'+bridge)
(out/'TestBridge3.lean').write_text(math+'def '+base+'.H3 : Prop :='+target+bridge+reduction+'#print axioms '+ns+'.main\n#print axioms '+u+'.main\n')
