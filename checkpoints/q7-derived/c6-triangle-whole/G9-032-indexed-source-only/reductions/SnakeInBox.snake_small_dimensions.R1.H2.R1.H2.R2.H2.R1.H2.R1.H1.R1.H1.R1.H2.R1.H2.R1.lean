import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
set_option maxHeartbeats 8000000 in
theorem bank7 : ∀ j : Fin 51, 2≤j.val → j.val<23 →
    ∃ q ∈ ([(11,13),(11,19),(11,24),(11,31),(11,33),(11,35),(11,36),(11,47),(24,31),(24,59),(25,31),(25,33),(25,34),(31,33),(31,47),(31,59),(33,34),(33,38),(33,62),(35,37),(47,55)] : List (Nat × Nat)), ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) = [0,40,48,7]++[q.1,q.2] := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
  decide +kernel
theorem distinct7 : ∀ q ∈ ([(11,13),(11,19),(11,24),(11,31),(11,33),(11,35),(11,36),(11,47),(24,31),(24,59),(25,31),(25,33),(25,34),(31,33),(31,47),(31,59),(33,34),(33,38),(33,62),(35,37),(47,55)] : List (Nat × Nat)), ([0,40,48,7]++[q.1,q.2]).Nodup := by
  decide +kernel
set_option maxHeartbeats 8000000 in
theorem bank9 : ∀ j : Fin 51, 23≤j.val → j.val<27 →
    ∃ q ∈ ([(17,24),(17,57),(24,55),(31,55)] : List (Nat × Nat)), ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) = [0,40,48,9]++[q.1,q.2] := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
  decide +kernel
theorem distinct9 : ∀ q ∈ ([(17,24),(17,57),(24,55),(31,55)] : List (Nat × Nat)), ([0,40,48,9]++[q.1,q.2]).Nodup := by
  decide +kernel
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧ ([0,40,48,7] : List Nat) ⊆ d∧ (∃ q ∈ ([(11,13),(11,19),(11,24),(11,31),(11,33),(11,35),(11,36),(11,47),(24,31),(24,59),(25,31),(25,33),(25,34),(31,33),(31,47),(31,59),(33,34),(33,38),(33,62),(35,37),(47,55)] : List (Nat × Nat)), d.Perm ([0,40,48,7]++[q.1,q.2]))) → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧ ([0,40,48,9] : List Nat) ⊆ d∧ (∃ q ∈ ([(17,24),(17,57),(24,55),(31,55)] : List (Nat × Nat)), d.Perm ([0,40,48,9]++[q.1,q.2]))) → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro a b z w d hp j lo hi sub
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  by_cases sep : j.val < 23
  · obtain ⟨q,hq,eq⟩ := bank7 j (by omega) (by omega)
    rw [eq] at sub
    have rootSub : ([0,40,48,7] : List Nat) ⊆ d := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have perm := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.samePorts d _ dn (distinct7 q hq) dl (by simp) sub
    exact a z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,rootSub,⟨q,hq,perm⟩⟩
  · obtain ⟨q,hq,eq⟩ := bank9 j (by omega) (by omega)
    rw [eq] at sub
    have rootSub : ([0,40,48,9] : List Nat) ⊆ d := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have perm := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.samePorts d _ dn (distinct9 q hq) dl (by simp) sub
    exact b z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,rootSub,⟨q,hq,perm⟩⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
