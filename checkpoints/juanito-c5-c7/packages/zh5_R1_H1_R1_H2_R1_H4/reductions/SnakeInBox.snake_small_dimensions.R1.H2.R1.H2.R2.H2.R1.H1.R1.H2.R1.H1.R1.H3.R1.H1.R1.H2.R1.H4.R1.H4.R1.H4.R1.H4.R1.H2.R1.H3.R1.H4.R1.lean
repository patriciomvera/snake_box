import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2628, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = true → f 28 = false → f 40 = false → f 44 = false → f 52 = false → f 56 = false → f 104 = false → f 120 = false → f 80 = false → f 128 = false → f 95 = true → f 31 = false → f 68 = false → f 3 = false → f 30 = false → f 108 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2628, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = true → f 28 = false → f 40 = false → f 44 = false → f 52 = false → f 56 = false → f 104 = false → f 120 = false → f 80 = false → f 128 = false → f 95 = true → f 31 = false → f 68 = false → f 3 = false → f 30 = false → f 108 = false → f 110 = true → False
def H3 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2628, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = true → f 28 = false → f 40 = false → f 44 = false → f 52 = false → f 56 = false → f 104 = false → f 120 = false → f 80 = false → f 128 = false → f 95 = true → f 31 = false → f 68 = false → f 3 = false → f 30 = false → f 108 = false → f 110 = false → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  cases bv0 : f 108
  · cases bv2 : f 110
    · exact h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 bv0 bv2
    · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 bv0 bv2
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
