import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →
  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b
  ¬seen 55 true → ¬seen 19 true → seen 51 false → seen 19 false → False
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →
  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b
  ¬seen 55 true → ¬seen 19 true → seen 51 false → ¬seen 19 false → False
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →
  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b
  ¬seen 55 true → ¬seen 19 true → ¬seen 51 false → seen 55 false → False
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →
  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b
  ¬seen 55 true → ¬seen 19 true → ¬seen 51 false → ¬seen 55 false → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1
  by_cases bc0 : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · by_cases bc1 : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = false
    · exact h1 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 bc0 bc1
    · exact h2 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 bc0 bc1
  · by_cases bc2 : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = false
    · exact h3 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 bc0 bc2
    · exact h4 s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 bc0 bc2
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
