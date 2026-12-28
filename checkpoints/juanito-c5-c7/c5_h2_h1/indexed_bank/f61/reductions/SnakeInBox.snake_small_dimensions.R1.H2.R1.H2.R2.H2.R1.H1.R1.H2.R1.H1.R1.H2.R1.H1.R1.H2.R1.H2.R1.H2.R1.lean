import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2696, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.f61BankH1H2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 56 = true → f 8 = true → f 24 = true → f 96 = false → f 124 = true → f 92 = false → f 106 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2696, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.f61BankH1H2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 56 = true → f 8 = true → f 24 = true → f 96 = false → f 124 = true → f 92 = false → f 106 = false → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf j0 j1 j2 j3 j4 j5
  cases bv0 : f 106
  · exact h2 f hf j0 j1 j2 j3 j4 j5 bv0
  · exact h1 f hf j0 j1 j2 j3 j4 j5 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
