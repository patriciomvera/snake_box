import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2628, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = true → f 28 = true → f 76 = false → f 95 = false → f 88 = false → f 40 = false → f 44 = false → f 52 = false → f 56 = true → f 55 = true → f 94 = false → f 124 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2628, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = true → f 28 = true → f 76 = false → f 95 = false → f 88 = false → f 40 = false → f 44 = false → f 52 = false → f 56 = true → f 55 = true → f 94 = false → f 124 = false → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  cases bv0 : f 124
  · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 bv0
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
