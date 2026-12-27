import Lean

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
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
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33, 35], has n → False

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
  has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 39], has n → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1


namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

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
  ∀ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7]] : List (List Nat)), (∀ n ∈ r, has n) → False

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
  ∀ r ∈ ([[0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24]] : List (List Nat)), (∀ n ∈ r, has n) → False

def H3 : Prop :=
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
  ∀ r ∈ ([[0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)), (∀ n ∈ r, has n) → False

def H4 : Prop :=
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
  has 0 → has 40 → has 48 →
  ∃ q' : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → q' i = q' j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ∃ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7], [0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24], [0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)), ∀ n ∈ r,
      ∃ i j, s i ≠ s j ∧ q' i = (fun h : Fin 6 => n.testBit h.val) ∧
        q' j = (fun h : Fin 6 => n.testBit h.val)

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1
  intro edge s q inj adj a b c d e f sum hb hc hd he shape has p0 p40 p48 n hn pn
  obtain ⟨v,iv,av,r,hr,ports⟩ := h4 s q inj adj a b c d e f sum hb hc hd he shape p0 p40 p48
  have hs : r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7]] : List (List Nat)) ++ ([[0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24]] : List (List Nat)) ++ ([[0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)) := by exact hr
  rcases List.mem_append.mp hs with hl|hr
  · rcases List.mem_append.mp hl with h|h
    · exact h1 s v iv av a b c d e f sum hb hc hd he shape r h ports
    · exact h2 s v iv av a b c d e f sum hb hc hd he shape r h ports
  · exact h3 s v iv av a b c d e f sum hb hc hd he shape r hr ports

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.main


namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R2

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
  ∀ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7]] : List (List Nat)), (∀ n ∈ r, has n) → False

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
  ∀ r ∈ ([[0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24]] : List (List Nat)), (∀ n ∈ r, has n) → False

def H3 : Prop :=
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
  ∀ r ∈ ([[0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)), (∀ n ∈ r, has n) → False

def H4 : Prop :=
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
  has 0 → has 40 → has 48 →
  ∃ q' : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → q' i = q' j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ∃ r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7], [0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24], [0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)), ∀ n ∈ r,
      ∃ i j, s i ≠ s j ∧ q' i = (fun h : Fin 6 => n.testBit h.val) ∧
        q' j = (fun h : Fin 6 => n.testBit h.val)

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2
  intro edge s q inj adj a b c d e f sum hb hc hd he shape has p0 p40 p48 n hn pn
  obtain ⟨v,iv,av,r,hr,ports⟩ := h4 s q inj adj a b c d e f sum hb hc hd he shape p0 p40 p48
  have hs : r ∈ ([[0, 40, 48, 11, 7], [0, 40, 48, 11, 13], [0, 40, 48, 11, 19], [0, 40, 48, 11, 31], [0, 40, 48, 11, 21], [0, 40, 48, 11, 55], [0, 40, 48, 25, 11], [0, 40, 48, 25, 26], [0, 40, 48, 25, 31], [0, 40, 48, 25, 7], [0, 40, 48, 25, 14], [0, 40, 48, 25, 35], [0, 40, 48, 25, 38], [0, 40, 48, 33, 34], [0, 40, 48, 33, 7]] : List (List Nat)) ++ ([[0, 40, 48, 33, 11], [0, 40, 48, 33, 25], [0, 40, 48, 33, 38], [0, 40, 48, 33, 31], [0, 40, 48, 35, 24], [0, 40, 48, 35, 7], [0, 40, 48, 35, 11], [0, 40, 48, 35, 37], [0, 40, 48, 35, 13], [0, 40, 48, 35, 31], [0, 40, 48, 7, 24], [0, 40, 48, 7, 31], [0, 40, 48, 7, 47], [0, 40, 48, 9, 17], [0, 40, 48, 9, 24]] : List (List Nat)) ++ ([[0, 12, 48, 7, 20], [0, 12, 48, 21, 24], [0, 12, 48, 31, 20], [0, 12, 48, 31, 36], [0, 12, 48, 61]] : List (List Nat)) := by exact hr
  rcases List.mem_append.mp hs with hl|hr
  · rcases List.mem_append.mp hl with h|h
    · exact h1 s v iv av a b c d e f sum hb hc hd he shape r h ports
    · exact h2 s v iv av a b c d e f sum hb hc hd he shape r h ports
  · exact h3 s v iv av a b c d e f sum hb hc hd he shape r hr ports

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R2

#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R2.main
