import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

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
  ∀ r ∈ ([[0, 40, 48, 33, 34]] : List (List Nat)), (∀ n ∈ r, has n) →
  ∃ z : Fin 52 → Fin 128,
    Function.Injective z ∧
    (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
    (z 0).val < 64 ∧
    64 ≤ (z 51).val ∧
    (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) ∧
    (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y)

def H2 : Prop :=
  ∀ z : Fin 52 → Fin 128,
  Function.Injective z →
  (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
  (z 0).val < 64 →
  64 ≤ (z 51).val →
  (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) →
  (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro hb hr
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1
  intro edge s q inj adj a b c d e f sum hbb hc hd he shape has r mem ports
  obtain ⟨z,zi,za,z0,z1,zports,zorient⟩ := hb s q inj adj a b c d e f sum hbb hc hd he shape r mem ports
  exact hr z zi za z0 z1 zports zorient

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
