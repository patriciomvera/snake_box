import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
 (f 10 → f 74 → f 76 → False) ∧ (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False) ∧ (¬f 2 → ¬f 36 → ¬f 100 → False) ∧ (¬f 12 → ¬f 43 → ¬f 107 → False) ∧ (f 84 → f 96 → f 120 → f 126 → False) ∧ (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False) ∧ (¬f 12 → ¬f 63 → ¬f 127 → False) ∧ (f 12 → False) ∧ (¬f 67 → False) ∧ (f 112 → False) ∧ (f 124 → False) ∧ (¬f 60 → False) ∧ (¬f 76 → False) ∧ (f 44 → False) ∧ (f 68 → False) ∧ (¬f 96 → False) ∧ (f 80 → False) ∧ (¬f 48 → False) ∧ (¬f 84 → False) ∧ (f 92 → False) ∧ (¬f 103 → False) ∧ (f 36 → False) ∧ (f 100 → False) ∧ (¬f 38 → False) ∧ (¬f 27 → False) ∧ (f 99 → False)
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
 (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 106 → False) ∧ (¬f 12 → ¬f 44 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 124 → False) ∧ (f 67 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) ∧ (¬f 12 → ¬f 44 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 112 → ¬f 124 → False) ∧ (f 52 → f 116 → False) ∧ (f 48 → f 60 → f 64 → f 76 → f 84 → ¬f 94 → f 96 → False)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro v1 v2 z w d h
  obtain ⟨t94,t95,t98,t100,t105,t112,t118,t128,t129,t133,t137,t138,t139,t140,t141,t142,t143,t144,t151,t152,t156,t159,t160,t161,t162,t163⟩ := v1 z w d h
  obtain ⟨t54,t60,t75,t80,t89,t97⟩ := v2 z w d h
  exact ⟨t54,t60,t75,t80,t89,t94,t95,t97,t98,t100,t105,t112,t118,t128,t129,t133,t137,t138,t139,t140,t141,t142,t143,t144,t151,t152,t156,t159,t160,t161,t162,t163⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
