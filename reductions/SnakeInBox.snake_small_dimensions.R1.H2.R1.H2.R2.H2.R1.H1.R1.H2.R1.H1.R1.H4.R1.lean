import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∃ y ∈ ([7, 19, 21, 35, 37, 55, 60] : List Nat), ∀ m ∈ ([0, 12, 48, 31, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∃ y ∈ ([7, 11, 22, 25, 26, 41, 42, 60] : List Nat), ∀ m ∈ ([0, 12, 48, 21, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∃ y ∈ ([11, 19] : List Nat), ∀ m ∈ ([0, 12, 48, 7, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) → False

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h31 h21 h7
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H4
  dsimp only
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape hcase
  rcases hcase with ⟨y, hy, hp⟩ | ⟨p, hp, hports⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · apply h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape
      refine ⟨60, by decide, ?_⟩
      intro m hm
      exact hp m (by simpa [or_assoc, or_left_comm, or_comm] using hm)
    · apply h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape
      refine ⟨60, by decide, ?_⟩
      intro m hm
      exact hp m (by simpa [or_assoc, or_left_comm, or_comm] using hm)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨7, by decide, hports⟩
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨19, by decide, hports⟩
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨21, by decide, hports⟩
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨35, by decide, hports⟩
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨37, by decide, hports⟩
    · exact h31 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨55, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨7, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨11, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨22, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨25, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨26, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨41, by decide, hports⟩
    · exact h21 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨42, by decide, hports⟩
    · exact h7 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨11, by decide, hports⟩
    · exact h7 s q inj adj a b c d e f sum b2 c2 d2 e2 shape ⟨19, by decide, hports⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
