import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
theorem samePorts (d s : List Nat) (hd : d.Nodup) (hs : s.Nodup)
    (dl : d.length = 6) (sl : s.length = 6) (sub : s⊆d) : d.Perm s := by
  apply (List.perm_ext_iff_of_nodup hd hs).mpr
  intro x
  refine ⟨?_,fun h=>sub h⟩
  intro hx
  by_contra no
  have t := (List.nodup_cons.mpr ⟨no,hs⟩).length_le_of_subset
    (show x::s ⊆ d from fun y hy => by
      rcases List.mem_cons.mp hy with rfl | m
      · exact hx
      · exact sub m)
  simp [dl,sl] at t
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 0≤j.val → j.val<2 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 2≤j.val → j.val<27 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 27≤j.val → j.val<48 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,40,48,33] : List Nat) ⊆ d∧ (∃ q ∈ ([(31,34),(31,38),(34,36)] : List (Nat × Nat)), d.Perm ([0,40,48,33]++[q.1,q.2]))) → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c g z w d hp ex
  obtain ⟨j,hj⟩ := ex
  by_cases j0 : j.val < 2
  · exact a z w d hp j (by omega) j0 hj
  by_cases j1 : j.val < 27
  · exact b z w d hp j (by omega) j1 hj
  by_cases j2 : j.val < 48
  · exact c z w d hp j (by omega) j2 hj
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  have cases : j.val=48 ∨ j.val=49 ∨ j.val=50 := by omega
  rcases cases with e|e|e
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[48]?.getD []) = ([0,40,48,33,31,34] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,31,34] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,31,34]) hx)
    have perm : d.Perm [0,40,48,33,31,34] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(31,34),by decide,perm⟩⟩
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[49]?.getD []) = ([0,40,48,33,31,38] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,31,38] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,31,38]) hx)
    have perm : d.Perm [0,40,48,33,31,38] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(31,38),by decide,perm⟩⟩
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[50]?.getD []) = ([0,40,48,33,34,36] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,34,36] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,34,36]) hx)
    have perm : d.Perm [0,40,48,33,34,36] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(34,36),by decide,perm⟩⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
