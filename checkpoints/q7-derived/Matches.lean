import Definitions

theorem check_C2_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
      (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
        (fun t => t.1 a != t.2 a)
       (∀ a, c 0 ≤ c a) ∧
       (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
       c 0 ≤ 1)) := rfl

theorem check_C2_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
      (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
        (fun t => t.1 a != t.2 a)
       (∀ a, c 0 ≤ c a) ∧
       (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
       c 0 = 2)) := rfl

theorem check_C2_H1_H3 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
      (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
        (fun t => t.1 a != t.2 a)
       (∀ a, c 0 ≤ c a) ∧
       (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
       c 0 = 3)) := rfl

theorem check_C2_H1_H4 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H4 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
      (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
        (fun t => t.1 a != t.2 a)
       (∀ a, c 0 ≤ c a) ∧
       (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
       c 0 = 4)) := rfl

theorem check_C2_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_C2_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 0 →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        (∀ k, m 0 k = false) ∧
        (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
          ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

theorem check_C2_H2_H3 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 13 →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        (∀ k, m 0 k = false) ∧
        (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
          ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

theorem check_C2_H2_H4 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        (∀ k, m 0 k = false) ∧
        (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
          ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

theorem check_C2_H3_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → b = 25 → a ≤ c →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        (∀ k, m 0 k = false) ∧
        (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
          ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

theorem check_C2_H3_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H2 = (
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
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

theorem check_C3_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem same_check_C3_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 = OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := rfl
#print axioms same_check_C3_H1_H1

theorem check_C3_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    let cut := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) →
        let z : Fin (u+1+1) → Fin 6 → Bool :=
          Fin.cases w (fun i => x (if e.val = 0 then i else i.rev))
        ((u ≠ 11 ∧ v ≠ 0) → blocked (u+1) v z y) ∧
        (u ≠ v → blocked v (u+1) y z)
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 24 → min a c ≤ min b d →
      let A := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let B := fun i : Fin (b+1) => q ⟨(a+1)+i.val,by omega⟩
      let C := fun i : Fin (c+1) => q ⟨(a+1)+(b+1)+i.val,by omega⟩
      let D := fun i : Fin (d+1) => q ⟨(a+1)+(b+1)+(c+1)+i.val,by omega⟩
      (cut a c A C ∧ cut c a C A) → (cut b d B D ∧ cut d b D B) →
      a = 0 → False) := rfl

theorem check_C3_H1_H3 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    let cut := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) →
        let z : Fin (u+1+1) → Fin 6 → Bool :=
          Fin.cases w (fun i => x (if e.val = 0 then i else i.rev))
        ((u ≠ 11 ∧ v ≠ 0) → blocked (u+1) v z y) ∧
        (u ≠ v → blocked v (u+1) y z)
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 24 → min a c ≤ min b d →
      let A := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let B := fun i : Fin (b+1) => q ⟨(a+1)+i.val,by omega⟩
      let C := fun i : Fin (c+1) => q ⟨(a+1)+(b+1)+i.val,by omega⟩
      let D := fun i : Fin (d+1) => q ⟨(a+1)+(b+1)+(c+1)+i.val,by omega⟩
      (cut a c A C ∧ cut c a C A) → (cut b d B D ∧ cut d b D B) →
      1 ≤ min a c ∧ min a c ≤ 11 → False) := rfl

theorem check_C3_H1_H4 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H4 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    let cut := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) →
        let z : Fin (u+1+1) → Fin 6 → Bool :=
          Fin.cases w (fun i => x (if e.val = 0 then i else i.rev))
        ((u ≠ 11 ∧ v ≠ 0) → blocked (u+1) v z y) ∧
        (u ≠ v → blocked v (u+1) y z)
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 24 → min a c ≤ min b d →
      let A := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let B := fun i : Fin (b+1) => q ⟨(a+1)+i.val,by omega⟩
      let C := fun i : Fin (c+1) => q ⟨(a+1)+(b+1)+i.val,by omega⟩
      let D := fun i : Fin (d+1) => q ⟨(a+1)+(b+1)+(c+1)+i.val,by omega⟩
      (cut a c A C ∧ cut c a C A) → (cut b d B D ∧ cut d b D B) →
      a = 12 ∧ b = 12 ∧ c = 12 ∧ d = 12 → False) := rfl

theorem check_C3_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem same_check_C3_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 = OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := rfl
#print axioms same_check_C3_H2_H1

theorem check_C3_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 25 →
      let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
      a = 0 → blocked a c l f → False) := rfl

theorem check_C3_H2_H3 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 25 →
      let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
      1 ≤ min a c ∧ min a c ≤ 11 → blocked a c l f → blocked c a f l → False) := rfl

theorem check_C3_H2_H4 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H4 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
        (y : Fin (v+1) → Fin 6 → Bool) =>
      ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
        (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
        (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a+c = 25 →
      let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
      let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
      min a c = 12 → (a = 13 → blocked a c l f) → (c = 13 → blocked c a f l) → False) := rfl

theorem check_C3_H3_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem same_check_C3_H3_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H1 = OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := rfl
#print axioms same_check_C3_H3_H1

theorem check_C3_H3_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a = 0 → c = 26 → False) := rfl

theorem check_C3_H3_H3 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ k, q 0 k = false) →
      ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      a = 13 → c = 13 → False) := rfl

theorem check_C4_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
      let p := q ⟨a,by omega⟩
      let v := q ⟨a+1+b+1,by omega⟩
      let x := q ⟨a+1+b+1+c,by omega⟩
      let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
      let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
      b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
      (b+d) % 2 = 0 → False) := rfl

theorem check_C4_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
      let p := q ⟨a,by omega⟩
      let v := q ⟨a+1+b+1,by omega⟩
      let x := q ⟨a+1+b+1+c,by omega⟩
      let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
      let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
      b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
      (b+d) % 2 = 1 → False) := rfl

theorem check_PAIR_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 14 ≤ u ∧ u ≤ 17 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 0 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 14 ≤ u ∧ u ≤ 17 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 3 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 18 ≤ u ∧ u ≤ 21 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 0 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 18 ≤ u ∧ u ≤ 21 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 3 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H3_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 22 ≤ u ∧ u ≤ 24 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 0 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H3_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 22 ≤ u ∧ u ≤ 24 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 3 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H4_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H4_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 0 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_PAIR_H4_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H4_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧
        (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
          ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 3 else i.val))) ∧
        ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

theorem check_C5_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 = (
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
    has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33, 35], has n → False) := rfl

theorem check_C5_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 = (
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
    has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 39], has n → False) := rfl

theorem check_C5_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 = (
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
    has 0 → has 12 → has 48 → ∀ n ∈ [7, 21, 31, 61], has n → False) := rfl

theorem check_C5_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 = (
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
    has 0 → has 12 → has 48 → ∀ n ∈ [3, 15, 23, 29, 60, 63], has n → False) := rfl

theorem check_C6_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
    let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
      q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
    has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33], has n → False) := rfl

theorem check_C6_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
    let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
      q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
    has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 35, 39], has n → False) := rfl

theorem check_C6_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
    let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
    let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
    let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ near v w
    ¬triangle →
    let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
      q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
    has 0 → has 12 → has 48 → ∀ n ∈ [7, 21], has n → False) := rfl

theorem check_C6_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
    let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
    let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
    let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ near v w
    ¬triangle →
    let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
      q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
    has 0 → has 12 → has 48 → ∀ n ∈ [3, 15, 23, 29, 31, 60, 61, 63], has n → False) := rfl

theorem check_C7_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
      (∀ a, p (Fin.last 51) a = true) ∧
      ¬ (∀ a : Fin 7,
        let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
        let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
        let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
        let edge := fun u v : Fin 6 → Bool =>
          ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
        let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
        ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := rfl

theorem check_C7_H1_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
      (∀ a, p (Fin.last 51) a = true) ∧
      (∀ a : Fin 7,
        let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
        let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
        let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
        let edge := fun u v : Fin 6 → Bool =>
          ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
        let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
        ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := rfl

theorem check_C7_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
      (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true) ∧
      ¬ (∀ a : Fin 7,
        let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
        let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
        let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
        let edge := fun u v : Fin 6 → Bool =>
          ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
        let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
        ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := rfl

theorem check_C7_H2_H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
      (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true) ∧
      (∀ a : Fin 7,
        let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
        let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
        let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
        let edge := fun u v : Fin 6 → Bool =>
          ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
        let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
        ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := rfl
