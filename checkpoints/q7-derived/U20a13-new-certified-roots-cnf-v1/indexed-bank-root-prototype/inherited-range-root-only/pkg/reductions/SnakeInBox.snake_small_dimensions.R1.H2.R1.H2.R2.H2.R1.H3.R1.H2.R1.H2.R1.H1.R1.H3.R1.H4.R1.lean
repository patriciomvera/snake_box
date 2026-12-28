import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1

import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
∀ ls ∈ ([[0,20,40,48,13,14,25],[0,20,40,48,13,14,31],[0,20,40,48,13,14,60],[0,20,40,48,13,14,61],[0,20,40,48,13,19,25],[0,20,40,48,13,19,31],[0,20,40,48,13,25,26],[0,20,40,48,13,25,31],[0,20,40,48,13,25,37],[0,20,40,48,13,25,47],[0,20,40,48,13,25,60],[0,20,40,48,13,25,61],[0,20,40,48,13,26,31],[0,20,40,48,13,26,60],[0,20,40,48,13,31,47],[0,20,40,48,13,31,61],[0,20,40,48,13,31,62]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False

def H2 : Prop :=
∀ ls ∈ ([[0,20,40,48,19,25,26],[0,20,40,48,19,25,31],[0,20,40,48,19,25,35],[0,20,40,48,19,31,35],[0,20,40,48,19,31,47]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False

def H3 : Prop :=
∀ ls ∈ ([[0,60,12,48,7,11,19],[0,60,12,48,7,11,21],[0,60,12,48,7,11,55],[0,60,12,48,7,19,21],[0,60,12,48,7,19,25],[0,60,12,48,7,19,31],[0,60,12,48,7,19,47],[0,60,12,48,7,21,22],[0,60,12,48,7,21,25],[0,60,12,48,7,21,37],[0,60,12,48,7,21,38],[0,60,12,48,7,21,55]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4
  dsimp only
  intro b cs hb k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with e|e|e
  all_goals have eb := (Prod.mk.inj e).1; have ecs := (Prod.mk.inj e).2; subst b; subst cs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact h1 _ (by decide)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    all_goals exact h2 _ (by decide)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact h3 _ (by decide)

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
