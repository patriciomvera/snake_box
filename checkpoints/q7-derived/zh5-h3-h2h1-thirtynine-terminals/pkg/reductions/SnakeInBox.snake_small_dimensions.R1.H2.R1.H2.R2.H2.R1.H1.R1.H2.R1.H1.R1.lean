import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

namespace C5H2H1Shared

theorem layer0_if_beq (a b : Bool) :
    (if a = b then (0 : Nat) else 1) = 0 ↔ (a == b) = true := by
  cases a <;> cases b <;> decide

theorem layer1_if_beq (a b : Bool) :
    (if a = b then (0 : Nat) else 1) = 1 ↔ (a == b) = false := by
  cases a <;> cases b <;> decide

theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2, hx.2⟩

end C5H2H1Shared

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [7, 21, 31, 61], has n →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)))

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
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  ((∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) ∨
   (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val))) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro cut h61 hzh5 hrest s q inj adj a b c d e f sum b2 c2 d2 e2 shape port near triangle nt has p0 p12 p48 n hn pn
  obtain ⟨v, vi, va, hcase⟩ := cut s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 n hn pn
  rcases hcase with h_f61 | h_zh5 | h_sq | h_rem
  · exact h61 s v vi va a b c d e f sum b2 c2 d2 e2 shape h_f61
  · exact hzh5 s v vi va a b c d e f sum b2 c2 d2 e2 shape h_zh5
  · exact hrest s v vi va a b c d e f sum b2 c2 d2 e2 shape (Or.inl h_sq)
  · exact hrest s v vi va a b c d e f sum b2 c2 d2 e2 shape (Or.inr h_rem)

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
