import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a
def H2 : Prop :=
  (
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a) →
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 26 → a ≤ c →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H2 := fun a b => b a
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
