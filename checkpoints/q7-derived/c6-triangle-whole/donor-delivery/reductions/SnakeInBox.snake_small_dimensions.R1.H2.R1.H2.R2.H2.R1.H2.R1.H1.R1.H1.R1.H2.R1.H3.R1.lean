import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
set_option maxHeartbeats 8000000 in
theorem bank11 : ∀ j : Fin 51, 27≤j.val → j.val<45 →
    ∃ q ∈ ([(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] : List (Nat × Nat)), ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) = [0,40,48,11]++[q.1,q.2] := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
  decide +kernel
theorem distinct11 : ∀ q ∈ ([(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] : List (Nat × Nat)), ([0,40,48,11]++[q.1,q.2]).Nodup := by
  decide +kernel
set_option maxHeartbeats 8000000 in
theorem bank25 : ∀ j : Fin 51, 45≤j.val → j.val<48 →
    ∃ q ∈ ([(26,28),(31,33),(33,38)] : List (Nat × Nat)), ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) = [0,40,48,25]++[q.1,q.2] := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
  decide +kernel
theorem distinct25 : ∀ q ∈ ([(26,28),(31,33),(33,38)] : List (Nat × Nat)), ([0,40,48,25]++[q.1,q.2]).Nodup := by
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
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧ ([0,40,48,11] : List Nat) ⊆ d∧ (∃ q ∈ ([(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] : List (Nat × Nat)), d.Perm ([0,40,48,11]++[q.1,q.2]))) → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧ ([0,40,48,25] : List Nat) ⊆ d∧ (∃ q ∈ ([(26,28),(31,33),(33,38)] : List (Nat × Nat)), d.Perm ([0,40,48,25]++[q.1,q.2]))) → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro a b z w d hp j lo hi sub
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  by_cases sep : j.val < 45
  · obtain ⟨q,hq,eq⟩ := bank11 j (by omega) (by omega)
    rw [eq] at sub
    have rootSub : ([0,40,48,11] : List Nat) ⊆ d := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have perm := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.samePorts d _ dn (distinct11 q hq) dl (by simp) sub
    exact a z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,rootSub,⟨q,hq,perm⟩⟩
  · obtain ⟨q,hq,eq⟩ := bank25 j (by omega) (by omega)
    rw [eq] at sub
    have rootSub : ([0,40,48,25] : List Nat) ⊆ d := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have perm := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.samePorts d _ dn (distinct25 q hq) dl (by simp) sub
    exact b z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,rootSub,⟨q,hq,perm⟩⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
