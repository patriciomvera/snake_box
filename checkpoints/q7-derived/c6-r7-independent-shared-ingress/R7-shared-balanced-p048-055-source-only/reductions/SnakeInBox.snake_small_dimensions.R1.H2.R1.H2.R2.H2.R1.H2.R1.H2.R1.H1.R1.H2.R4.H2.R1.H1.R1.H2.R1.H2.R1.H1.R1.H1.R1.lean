import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<17503, ∃ k, (((if i<17502 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x241009041000181020001400000044581a2004101010002000140020002000120)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 0 ≤ i → i < 1344 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<17503, ∃ k, (((if i<17502 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x241009041000181020001400000044581a2004101010002000140020002000120)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 1344 ≤ i → i < 2688 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H3 : Prop := ∀ f : Nat → Bool, (∀ i<17503, ∃ k, (((if i<17502 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x241009041000181020001400000044581a2004101010002000140020002000120)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 2688 ≤ i → i < 4032 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H4 : Prop := ∀ f : Nat → Bool, (∀ i<17503, ∃ k, (((if i<17502 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x241009041000181020001400000044581a2004101010002000140020002000120)) : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i : Nat, 4032 ≤ i → i < 5440 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b c d f hf i hi
  by_cases q1 : i < 1344
  · exact a f hf i (by omega) q1
  by_cases q2 : i < 2688
  · exact b f hf i (by omega) q2
  by_cases q3 : i < 4032
  · exact c f hf i (by omega) q3
  exact d f hf i (by omega) hi
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
