import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
def H1 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2534, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = true → f 56 = true → f 52 = false → f 9 = false → f 40 = true → f 72 = true → f 111 = false → f 108 = true → False
def H2 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2534, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = true → f 56 = true → f 52 = false → f 9 = false → f 40 = true → f 72 = true → f 111 = false → f 108 = false → f 62 = true → False
def H3 : Prop :=
  ∀ f : Nat → Bool,
    (∀ i < 2534, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3) i : Nat).testBit k = true ∧ f (k / 2) = (k % 2 == 0)) →
    f 84 = false → f 88 = true → f 56 = true → f 52 = false → f 9 = false → f 40 = true → f 72 = true → f 111 = false → f 108 = false → f 62 = false → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 f hf j0 j1 j2 j3 j4 j5 j6 j7
  cases bv0 : f 108
  · cases bv2 : f 62
    · exact h3 f hf j0 j1 j2 j3 j4 j5 j6 j7 bv0 bv2
    · exact h2 f hf j0 j1 j2 j3 j4 j5 j6 j7 bv0 bv2
  · exact h1 f hf j0 j1 j2 j3 j4 j5 j6 j7 bv0
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
