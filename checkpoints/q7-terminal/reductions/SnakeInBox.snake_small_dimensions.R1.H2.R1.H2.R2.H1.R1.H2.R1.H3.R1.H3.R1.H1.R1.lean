import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0) →
  ∃ h ∈ ([6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075, 9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555, 11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ¬ (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0) →
  ∃ h ∈ ([6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075, 9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555, 11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro l r z j e
  exact Classical.byCases (p := (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0)) (l z j e) (r z j e)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
