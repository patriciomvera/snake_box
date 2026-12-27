import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 71 → ¬f 73 → ¬f 78 → ¬f 80 → f 82 → f 84 → ¬f 88 → f 90 → ¬f 102 → ¬f 104 → False) ∧ (¬f 12 → ¬f 20 → ¬f 66 → f 76 → ¬f 88 → f 94 → f 96 → ¬f 116 → False) ∧ (f 27 → f 42 → f 48 → ¬f 52 → f 62 → ¬f 124 → ¬f 188 → False) ∧ (¬f 20 → ¬f 68 → ¬f 83 → ¬f 88 → ¬f 92 → ¬f 116 → False) ∧ (¬f 73 → ¬f 78 → f 87 → f 95 → f 96 → ¬f 109 → False) ∧ (¬f 20 → f 67 → f 76 → f 87 → f 96 → ¬f 116 → False) ∧ (¬f 20 → f 76 → ¬f 82 → f 96 → ¬f 116 → False) ∧ (¬f 20 → f 76 → ¬f 83 → f 86 → f 90 → False) ∧ (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False) ∧ (f 32 → ¬f 43 → ¬f 52 → False) ∧ (¬f 103 → False) ∧ (f 124 → False) ∧ (¬f 76 → False) ∧ (¬f 48 → False) ∧ (f 102 → False) ∧ (¬f 38 → False) ∧ (f 12 → False) ∧ (f 66 → False) ∧ (f 68 → False) ∧ (f 39 → False) ∧ (f 88 → False) ∧ (f 36 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 39 → f 67 → f 103 → f 107 → f 120 → f 127 → False) ∧ (¬f 32 → f 76 → f 84 → ¬f 94 → f 96 → f 127 → False)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro v1 v2 z w d h
  obtain ⟨t93,t125,t121,t120,t70,t113,t119,t115,t150,t134,t156,t137,t139,t144,t155,t161,t128,t131,t141,t146,t153,t159⟩ := v1 z w d h
  obtain ⟨t81,t84⟩ := v2 z w d h
  exact ⟨t93,t125,t121,t120,t81,t70,t84,t113,t119,t115,t150,t134,t156,t137,t139,t144,t155,t161,t128,t131,t141,t146,t153,t159⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
