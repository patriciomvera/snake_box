import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  ∀ r ∈ ([[0, 40, 48, 33, 34]] : List (List Nat)), (∀ n ∈ r, has n) → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  ∀ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 7]] : List (List Nat)), (∀ n ∈ r, has n) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro hp hr
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H1
  intro edge s q inj adj a b c d e f sum hb hc hd he shape has r mem ports
  have split : r ∈ ([[0, 40, 48, 33, 34]] : List (List Nat)) ∨ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 7]] : List (List Nat)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  rcases split with left | right
  · exact hp s q inj adj a b c d e f sum hb hc hd he shape r left ports
  · exact hr s q inj adj a b c d e f sum hb hc hd he shape r right ports

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
