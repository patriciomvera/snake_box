import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<18675, ∃ k, (((if i<18674 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4201010101202214001000040204050181020002000091000010000101000000)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 0 ≤ i → i < 1536 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<18675, ∃ k, (((if i<18674 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4201010101202214001000040204050181020002000091000010000101000000)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 1536 ≤ i → i < 3072 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H3 : Prop := ∀ f : Nat → Bool, (∀ i<18675, ∃ k, (((if i<18674 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4201010101202214001000040204050181020002000091000010000101000000)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 3072 ≤ i → i < 4608 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H4 : Prop := ∀ f : Nat → Bool, (∀ i<18675, ∃ k, (((if i<18674 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4201010101202214001000040204050181020002000091000010000101000000)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 4608 ≤ i → i < 6204 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b c d f hf i hi
  by_cases q1 : i < 1536
  · exact a f hf i (by omega) q1
  by_cases q2 : i < 3072
  · exact b f hf i (by omega) q2
  by_cases q3 : i < 4608
  · exact c f hf i (by omega) q3
  exact d f hf i (by omega) hi
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
