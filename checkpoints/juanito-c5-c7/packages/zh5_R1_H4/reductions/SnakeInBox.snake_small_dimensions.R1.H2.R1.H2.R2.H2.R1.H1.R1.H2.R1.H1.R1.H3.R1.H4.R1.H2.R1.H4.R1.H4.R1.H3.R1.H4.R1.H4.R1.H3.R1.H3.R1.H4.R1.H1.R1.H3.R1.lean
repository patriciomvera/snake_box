import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = false → f 92 = false → f 76 = true → f 9 = false → f 23 = false → f 124 = false → f 44 = false → f 28 = false → f 108 = false → f 111 = false → f 87 = true → f 119 = false → f 126 = false → f 58 = true → f 60 = true → f 95 = false → f 97 = false → f 68 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = false → f 92 = false → f 76 = true → f 9 = false → f 23 = false → f 124 = false → f 44 = false → f 28 = false → f 108 = false → f 111 = false → f 87 = true → f 119 = false → f 126 = false → f 58 = true → f 60 = true → f 95 = false → f 97 = false → f 68 = false → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
  cases bv0 : f 68
  · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 bv0
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
