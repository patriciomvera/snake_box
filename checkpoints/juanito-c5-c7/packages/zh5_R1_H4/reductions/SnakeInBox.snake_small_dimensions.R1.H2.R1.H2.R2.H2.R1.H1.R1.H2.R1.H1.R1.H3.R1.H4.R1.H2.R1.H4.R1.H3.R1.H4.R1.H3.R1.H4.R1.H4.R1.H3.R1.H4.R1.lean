import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = true → f 108 = false → f 92 = false → f 43 = false → f 124 = true → f 76 = false → f 30 = false → f 127 = false → f 4 = false → f 31 = false → f 12 = true → f 122 = false → f 64 = false → f 102 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = true → f 108 = false → f 92 = false → f 43 = false → f 124 = true → f 76 = false → f 30 = false → f 127 = false → f 4 = false → f 31 = false → f 12 = true → f 122 = false → f 64 = false → f 102 = false → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  cases bv0 : f 102
  · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 bv0
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
