import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
  ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
    (r : Fin (c+1) → Fin 6 → Bool),
  ord a l → ord b m → ord c r →
  (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
  (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
  (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
  ∃ f : (Fin 6 → Bool) → Fin 6 → Bool,
  (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) ∧
  f (m 0) = (fun _ => false) ∧
  let xs := (List.ofFn fun i : Fin b => if h : 0+1+i.val < b+1 then m ⟨_,h⟩ else fun _ => false).map f
  xs.foldr (fun y recu u x => ∃ i : Fin 6, i.val ≤ u ∧
    (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ recu (max (i.val+1) u) y)
    (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (m 0)) ∧
  let z := 1 ||| ((xs.map fun w => (BitVec.ofBoolListLE (List.ofFn w)).toNat).take 8).foldr
    (fun x n => (1 <<< x) ||| n) (0 : Nat)
  (if z % 1009 ≤ 225 then 0 else if z % 1009 ≤ 552 then 1 else if z % 1009 ≤ 764 then 2 else 3 : Nat) ≠ 0

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
  ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
    (r : Fin (c+1) → Fin 6 → Bool),
  ord a l → ord b m → ord c r →
  (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
  (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
  (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
  ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
  (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
  f (m 0) = (fun _ => false) →
  let xs := (List.ofFn fun i : Fin b => if h : 0+1+i.val < b+1 then m ⟨_,h⟩ else fun _ => false).map f
  xs.foldr (fun y recu u x => ∃ i : Fin 6, i.val ≤ u ∧
    (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ recu (max (i.val+1) u) y)
    (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (m 0)) →
  let z := 1 ||| ((xs.map fun w => (BitVec.ofBoolListLE (List.ofFn w)).toNat).take 8).foldr
    (fun x n => (1 <<< x) ||| n) (0 : Nat)
  (if z % 1009 ≤ 225 then 0 else if z % 1009 ≤ 552 then 1 else if z % 1009 ≤ 764 then 2 else 3 : Nat) ≠ 1

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
  ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
    (r : Fin (c+1) → Fin 6 → Bool),
  ord a l → ord b m → ord c r →
  (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
  (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
  (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
  ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
  (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
  f (m 0) = (fun _ => false) →
  let xs := (List.ofFn fun i : Fin b => if h : 0+1+i.val < b+1 then m ⟨_,h⟩ else fun _ => false).map f
  xs.foldr (fun y recu u x => ∃ i : Fin 6, i.val ≤ u ∧
    (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ recu (max (i.val+1) u) y)
    (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (m 0)) →
  let z := 1 ||| ((xs.map fun w => (BitVec.ofBoolListLE (List.ofFn w)).toNat).take 8).foldr
    (fun x n => (1 <<< x) ||| n) (0 : Nat)
  (if z % 1009 ≤ 225 then 0 else if z % 1009 ≤ 552 then 1 else if z % 1009 ≤ 764 then 2 else 3 : Nat) ≠ 2

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
  ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
    (r : Fin (c+1) → Fin 6 → Bool),
  ord a l → ord b m → ord c r →
  (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
  (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
  (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
  ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
  (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
  f (m 0) = (fun _ => false) →
  let xs := (List.ofFn fun i : Fin b => if h : 0+1+i.val < b+1 then m ⟨_,h⟩ else fun _ => false).map f
  xs.foldr (fun y recu u x => ∃ i : Fin 6, i.val ≤ u ∧
    (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ recu (max (i.val+1) u) y)
    (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (m 0)) →
  let z := 1 ||| ((xs.map fun w => (BitVec.ofBoolListLE (List.ofFn w)).toNat).take 8).foldr
    (fun x n => (1 <<< x) ||| n) (0 : Nat)
  (if z % 1009 ≤ 225 then 0 else if z % 1009 ≤ 552 then 1 else if z % 1009 ≤ 764 then 2 else 3 : Nat) ≠ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  intro A B C D a b c len eq small
  rintro ⟨l,m,r,_,_,lo,mo,ro,lm,mr,lr⟩
  obtain ⟨f,h,o,n,e⟩ := A a b c len eq small l m r lo mo ro lm mr lr
  have e1 := B a b c len eq small l m r lo mo ro lm mr lr f h o n
  have e2 := C a b c len eq small l m r lo mo ro lm mr lr f h o n
  have e3 := D a b c len eq small l m r lo mo ro lm mr lr f h o n
  have impossible (z : Nat) :
      let v : Nat := if z % 1009 ≤ 225 then 0 else if z % 1009 ≤ 552 then 1 else if z % 1009 ≤ 764 then 2 else 3
      v ≠ 0 → v ≠ 1 → v ≠ 2 → v ≠ 3 → False := by
    dsimp only
    split_ifs <;> omega
  exact impossible _ e e1 e2 e3
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1
