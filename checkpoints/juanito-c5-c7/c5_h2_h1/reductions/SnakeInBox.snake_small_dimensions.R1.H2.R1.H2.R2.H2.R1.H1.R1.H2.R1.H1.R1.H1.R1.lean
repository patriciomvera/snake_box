import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let tri := fun r : Fin 52 → Fin 6 → Bool =>
    let port := fun u => ∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u
    ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w
  ¬tri q →
  let has := fun (r : Fin 52 → Fin 6 → Bool) (n : Nat) =>
    ∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => n.testBit h.val) ∧ r j = (fun h : Fin 6 => n.testBit h.val)
  has q 0 → has q 12 → has q 48 → has q 31 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ((∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 60, 31] : List Nat), has v m) ∨
     (∃ y ∈ ([7, 19, 21, 35, 37, 55] : List Nat), ∀ m ∈ ([0, 12, 48, 31, y] : List Nat), has v m))

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let tri := fun r : Fin 52 → Fin 6 → Bool =>
    let port := fun u => ∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u
    ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w
  ¬tri q →
  let has := fun (r : Fin 52 → Fin 6 → Bool) (n : Nat) =>
    ∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => n.testBit h.val) ∧ r j = (fun h : Fin 6 => n.testBit h.val)
  has q 0 → has q 12 → has q 48 → has q 21 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ¬tri v ∧
    ((∀ m ∈ ([0, 12, 48, 31] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 60, 21] : List Nat), has v m) ∨
     (∃ y ∈ ([7, 11, 22, 25, 26, 41, 42] : List Nat), ∀ m ∈ ([0, 12, 48, 21, y] : List Nat), has v m))

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let tri := fun r : Fin 52 → Fin 6 → Bool =>
    let port := fun u => ∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u
    ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w
  ¬tri q →
  let has := fun (r : Fin 52 → Fin 6 → Bool) (n : Nat) =>
    ∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => n.testBit h.val) ∧ r j = (fun h : Fin 6 => n.testBit h.val)
  has q 0 → has q 12 → has q 48 → has q 7 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ¬tri v ∧
    ((∀ m ∈ ([0, 12, 48, 21] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 31] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∃ y ∈ ([11, 19] : List Nat), ∀ m ∈ ([0, 12, 48, 7, y] : List Nat), has v m))

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ _ nt _ p0 p12 p48 n hn pn
  have from31 : ∀ (r : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → r i = r j → i = j) →
      (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, r i k ≠ r j k ∧ ∀ t, t ≠ k → r i t = r j t)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ¬(∃ u v w, (∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u) ∧
                 (∃ i j, s i ≠ s j ∧ r i = v ∧ r j = v) ∧
                 (∃ i j, s i ≠ s j ∧ r i = w ∧ r j = w) ∧
                 (u ≠ v ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t)) ∧
                 (u ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t)) ∧
                 (v ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t))) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (0 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (12 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (48 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (31 : Nat).testBit h.val)) →
      ∃ v : Fin 52 → Fin 6 → Bool,
        (∀ i j, s i = s j → v i = v j → i = j) ∧
        (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, v i k ≠ v j k ∧ ∀ t, t ≠ k → v i t = v j t)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
          i.val+1=j.val ∨ j.val+1=i.val) ∧
        ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val))) := by
    intro r ri ra rnt r0 r12 r48 r31
    obtain ⟨v, vi, va, hv⟩ := h1 s r ri ra a b c d e f sum b2 c2 d2 e2 shape rnt r0 r12 r48 r31
    rcases hv with h61 | hzh5 | hsq31 | ⟨y, hy, hrem31⟩
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inl hzh5)⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inl ⟨31, by decide, hsq31⟩))⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(31, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hrem31⟩))⟩
  have from21 : ∀ (r : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → r i = r j → i = j) →
      (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, r i k ≠ r j k ∧ ∀ t, t ≠ k → r i t = r j t)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ¬(∃ u v w, (∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u) ∧
                 (∃ i j, s i ≠ s j ∧ r i = v ∧ r j = v) ∧
                 (∃ i j, s i ≠ s j ∧ r i = w ∧ r j = w) ∧
                 (u ≠ v ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t)) ∧
                 (u ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t)) ∧
                 (v ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t))) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (0 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (12 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (48 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (21 : Nat).testBit h.val)) →
      ∃ v : Fin 52 → Fin 6 → Bool,
        (∀ i j, s i = s j → v i = v j → i = j) ∧
        (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, v i k ≠ v j k ∧ ∀ t, t ≠ k → v i t = v j t)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
          i.val+1=j.val ∨ j.val+1=i.val) ∧
        ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val))) := by
    intro r ri ra rnt r0 r12 r48 r21
    obtain ⟨v, vi, va, vnt, hv⟩ := h2 s r ri ra a b c d e f sum b2 c2 d2 e2 shape rnt r0 r12 r48 r21
    rcases hv with h31v | h61 | hsq21 | ⟨y, hy, hrem21⟩
    · exact from31 v vi va vnt (h31v 0 (by decide)) (h31v 12 (by decide)) (h31v 48 (by decide)) (h31v 31 (by decide))
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inl ⟨21, by decide, hsq21⟩))⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(21, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hrem21⟩))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · obtain ⟨v, vi, va, vnt, hv⟩ := h3 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 pn
    rcases hv with h21v | h31v | h61 | ⟨y, hy, hrem7⟩
    · exact from21 v vi va vnt (h21v 0 (by decide)) (h21v 12 (by decide)) (h21v 48 (by decide)) (h21v 21 (by decide))
    · exact from31 v vi va vnt (h31v 0 (by decide)) (h31v 12 (by decide)) (h31v 48 (by decide)) (h31v 31 (by decide))
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(7, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> decide, hrem7⟩))⟩
  · exact from21 q inj adj nt p0 p12 p48 pn
  · exact from31 q inj adj nt p0 p12 p48 pn
  · refine ⟨q, inj, adj, Or.inl (fun m hm => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> assumption

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
