import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = false → f 92 = false → f 76 = true → f 9 = false → f 23 = false → f 124 = true → f 87 = true → f 28 = false → f 107 = true → f 120 = false → f 56 = true → f 69 = false → f 95 = false → f 54 = true → f 97 = false → f 111 = false → f 81 = false → f 68 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = false → f 92 = false → f 76 = true → f 9 = false → f 23 = false → f 124 = true → f 87 = true → f 28 = false → f 107 = true → f 120 = false → f 56 = true → f 69 = false → f 95 = false → f 54 = true → f 97 = false → f 111 = false → f 81 = false → f 68 = false → f 62 = true → False
def H3 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2681, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = false → f 40 = false → f 104 = false → f 24 = false → f 52 = false → f 92 = false → f 76 = true → f 9 = false → f 23 = false → f 124 = true → f 87 = true → f 28 = false → f 107 = true → f 120 = false → f 56 = true → f 69 = false → f 95 = false → f 54 = true → f 97 = false → f 111 = false → f 81 = false → f 68 = false → f 62 = false → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
  cases bv0 : f 68
  · cases bv2 : f 62
    · exact h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 bv0 bv2
    · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 bv0 bv2
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
