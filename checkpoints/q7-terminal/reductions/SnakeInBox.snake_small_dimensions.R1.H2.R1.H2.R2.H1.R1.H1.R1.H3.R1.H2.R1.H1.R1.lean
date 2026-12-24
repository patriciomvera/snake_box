import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
(∃ D ∈ ([1, 9, 129, 2147483649, 22, 8201, 268435465, 105, 278, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 27) (j : Fin 6) => z i (p j)
  let k := (∑ i : Fin 26, if i.val ≠ 27 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 27) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1))
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
(∃ D ∈ ([1, 9, 129, 2147483649] : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 27) (j : Fin 6) => z i (p j)
  let k := (∑ i : Fin 26, if i.val ≠ 27 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 27) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1)) →
  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
(∃ D ∈ ([22, 8201, 268435465, 105, 278] : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 27) (j : Fin 6) => z i (p j)
  let k := (∑ i : Fin 26, if i.val ≠ 27 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 27) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1)) →
  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 27) ∨ (j.val + 1 = i.val ∧ j.val ≠ 27)) →
(∃ D ∈ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 27) (j : Fin 6) => z i (p j)
  let k := (∑ i : Fin 26, if i.val ≠ 27 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 27) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1)) →
  ∃ f : (Fin 6 → Bool) → Nat, (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit 14499974248376049297 (f a) = true ↔ ∃ i, z i = a
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro frame l m r z inj adj
  obtain ⟨d,h,w⟩ := frame z inj adj
  change d ∈ ([1, 9, 129, 2147483649] : List Nat) ++ [22, 8201, 268435465, 105, 278] ++ [32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] at h
  rw [List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · exact l z inj adj ⟨d,h,w⟩
  · exact m z inj adj ⟨d,h,w⟩
  · exact r z inj adj ⟨d,h,w⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
