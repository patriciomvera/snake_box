import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = false → f 30 = false → f 120 = true → f 60 = true → f 58 = false → f 68 = false → f 23 = true → f 36 = false → f 118 = true → f 119 = true → f 44 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = false → f 30 = false → f 120 = true → f 60 = true → f 58 = false → f 68 = false → f 23 = true → f 36 = false → f 118 = true → f 119 = true → f 44 = false → f 126 = true → False
def H3 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = false → f 30 = false → f 120 = true → f 60 = true → f 58 = false → f 68 = false → f 23 = true → f 36 = false → f 118 = true → f 119 = true → f 44 = false → f 126 = false → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  cases bv0 : f 44
  · cases bv2 : f 126
    · exact h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 bv0 bv2
    · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 bv0 bv2
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
