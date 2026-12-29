import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = true → f 120 = true → f 36 = false → f 66 = false → f 119 = true → f 68 = false → f 58 = true → f 69 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = true → f 120 = true → f 36 = false → f 66 = false → f 119 = true → f 68 = false → f 58 = true → f 69 = false → False
def H3 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = true → f 120 = true → f 36 = false → f 66 = false → f 119 = true → f 68 = false → f 58 = false → f 44 = true → False
def H4 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2645, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = true → f 116 = false → f 104 = false → f 108 = false → f 88 = false → f 92 = false → f 28 = false → f 56 = false → f 87 = true → f 120 = true → f 36 = false → f 66 = false → f 119 = true → f 68 = false → f 58 = false → f 44 = false → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  cases bv0 : f 58
  · cases bv2 : f 44
    · exact h4 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 bv0 bv2
    · exact h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 bv0 bv2
  · cases bv1 : f 69
    · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 bv0 bv1
    · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 bv0 bv1
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
