"""Assemble exact RUP refutation with all proved archived physical root links."""
import re,ast,sys,json
from pathlib import Path
def generate(group):
 p=Path('private-recovery')/group
 link=(p/(group+'Link.lean')).read_text()
 root,_,fifths=re.search(r'sub : (\[[^]]+\]) ⊆ d\) \(fit : Higher.KFifth.Fits (\[[^]]+\]) (\[[^]]+\]) d',link).groups()
 R=ast.literal_eval(root);Y=ast.literal_eval(fifths)
 n=len((p/'root_ids').read_text().splitlines())
 dest=Path('direct-rup')/group
 assert (dest/f'{group}Refutation.lean').exists()
 links=sorted((Path('root-link-source')/group).glob(f'{group}Links*.lean'))
 assert len(links)==(n+255)//256
 tag=f'{group}RootLink'
 s=f'import {group}Roots\n'+''.join('import '+q.stem+'\n'for q in links)
 s+=f'namespace Q7.KReach.{tag}\nopen Wedge CertK Q7.KReach Q7.KReach.{group}Public\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem sourceMatch : Q7Direct.{group}Roots.words = '+' ++ '.join(f'w{i}'for i in range(0,n,32))+' := by rfl\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem sound {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) (sub : {R} ⊆ d) (fit : Wedge.KFifth.Fits {R} {Y} d) :\n    ∀ w ∈ Q7Direct.{group}Roots.words, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
 s+='  rw [sourceMatch]\n  intro w hw\n'
 s+='  simp only [List.mem_append,or_assoc] at hw\n  rcases hw with '+'|'.join(['hW']*((n+31)//32))+'\n'
 for i in range(0,n,32):s+=f'  · exact link{i} h ori sub fit w hW\n'
 s+=f'end Q7.KReach.{tag}\n#print axioms Q7.KReach.{tag}.sound\n'
 (dest/f'{tag}.lean').write_text(s)
 s=f'import {tag}\nimport {group}Refutation\nnamespace Q7.KReach.{group}Group\nopen Wedge CertK Q7.KReach\n'
 s+=f'''
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem ban :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  ∀ y ∈ ({Y} : List Nat), (∀ n ∈ ({R} : List Nat) ++ [y], has n) → False := by
  intro edge s q inj adj a b c d e f sum hb hc hd he sh has y hy ports
  let p : Wedge.Path := fun i => (s i,q i)
  have good : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p good
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ({R} : List Nat) ++ [y] ⊆ u := by
    intro x hx
    have lt : x < 64 := by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx hy
      omega
    exact Carries.port (ports x hx) lt h
  have nd : (({R} : List Nat) ++ [y]).Nodup := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with '''+'|'.join(['rfl']*len(Y))+f'''
    all_goals decide
  have full : ∀ x,x ∈ u ↔ x ∈ ({R} : List Nat) ++ [y] := by
    intro x
    refine ⟨?_,fun e => incl e⟩
    intro a
    apply Classical.byContradiction
    intro no
    have b := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
      (show x::(({R}:List Nat) ++ [y]) ⊆ u from fun z hz => by
        rcases List.mem_cons.mp hz with rfl|m; exact a; exact incl m)
    simp [h.size] at b
  have sub : ({R} : List Nat) ⊆ u := fun x hx => incl (List.mem_append.mpr (.inl hx))
  have phys : Physical u t p := ⟨good,h,ne,fun x hx => (h.ports x).mp
    (sub ((show CertK.ports ⊆ {R} by decide) hx))⟩
  have fit : Wedge.KFifth.Fits {R} {Y} u :=
    ⟨y,hy,incl (by simp),fun x hx => (full x).mp hx⟩
  obtain ⟨v,hv,ori⟩ := orient phys
  exact Q7Direct.{group}.refutes ({tag}.sound hv ori sub fit)
end Q7.KReach.{group}Group
#print axioms Q7.KReach.{group}Group.ban
'''
 (dest/f'{group}Group.lean').write_text(s)
 print(group,'assembly source',len(s.encode()),len(links),'root modules')
if __name__=='__main__':
 for group in sys.argv[1:]:generate(group)
