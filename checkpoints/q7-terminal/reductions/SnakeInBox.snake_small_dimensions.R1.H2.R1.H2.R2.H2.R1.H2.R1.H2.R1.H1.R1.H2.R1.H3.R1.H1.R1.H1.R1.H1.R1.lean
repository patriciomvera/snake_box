import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
 (¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 64 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 99 → f 103 → f 120 → f 127 → False) ∧ (¬f 12 → ¬f 66 → f 70 → ¬f 75 → f 76 → ¬f 90 → ¬f 92 → False) ∧ (f 24 → ¬f 36 → f 56 → ¬f 100 → f 126 → f 127 → False) ∧ (¬f 12 → f 26 → ¬f 43 → ¬f 120 → False) ∧ (f 20 → ¬f 23 → f 52 → f 63 → False) ∧ (¬f 67 → False) ∧ (¬f 60 → False) ∧ (¬f 96 → False) ∧ (¬f 84 → False) ∧ (f 100 → False) ∧ (¬f 27 → False) ∧ (f 73 → False) ∧ (f 44 → False) ∧ (f 80 → False) ∧ (f 92 → False) ∧ (f 71 → False) ∧ (f 99 → False) ∧ (f 97 → False)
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
 let c := fun i j : Nat => j ≤ (([1,2,4,7,8,11] : List Nat).take i).countP (fun x => !w.contains x)
 (f 97 → False) → (¬f 42 → ¬f 106 → c 6 3 → False) ∧ (¬f 26 → ¬f 81 → ¬f 90 → c 6 3 → False)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro v1 v2 z w d h
  obtain ⟨p5421057,p5555919,p5400265,p5197973,p6081009,p5855348,p6062166,p6074231,p6085411,p6092415,p6092425,p5855350,p6062171,p6074233,p6085414,p6090855,p6092427,p603671⟩ := v1 z w d h
  obtain ⟨p359385,p1188313⟩ := v2 z w d h p603671
  exact ⟨p5421057,p5555919,p5400265,p5197973,p6081009,p5855348,p6062166,p6074231,p6085411,p6092415,p6092425,p5855350,p6062171,p6074233,p6085414,p6090855,p6092427,p359385,p1188313⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
