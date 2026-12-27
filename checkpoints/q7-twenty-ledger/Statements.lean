import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1

-- C2.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (n : Nat) (x : Fin (n+1) → Fin 6 → Bool), ord n x → n ≤ 26) := rfl

-- C2.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → 23 ≤ b ∧ b ≤ 24 →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

-- C2.H3
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (a b c : Nat), a+b+c = 49 → 25 ≤ b ∧ b ≤ 26 →
      ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
          (r : Fin (c+1) → Fin 6 → Bool),
        ord a l ∧ ord b m ∧ ord c r ∧
        (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := rfl

-- C3.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      max (a+c) (b+d) = 24 → False) := rfl

-- C3.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      max (a+c) (b+d) = 25 → False) := rfl

-- C3.H3
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
      max (a+c) (b+d) = 26 → False) := rfl

-- C4.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
      let col := fun i => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
      [col ⟨a,by omega⟩,col ⟨a+1+b+1,by omega⟩,col ⟨a+1+b+1+c,by omega⟩,
        col ⟨a+1+b+1+c+1+d+1,by omega⟩] ∈ [[0,37,54,56],[0,41,50,60],[0,53,38,56]] → False) := rfl

-- C4.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q i = q j → i = j) →
      (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
      List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
      let col := fun i => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
      [col ⟨a,by omega⟩,col ⟨a+1+b+1,by omega⟩,col ⟨a+1+b+1+c,by omega⟩,
        col ⟨a+1+b+1+c+1+d+1,by omega⟩] ∉ [[0,37,54,56],[0,41,50,60],[0,53,38,56]] → False) := rfl

-- PAIR.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H1 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 14 ≤ u ∧ u ≤ 17 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

-- PAIR.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H2 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 18 ≤ u ∧ u ≤ 21 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

-- PAIR.H3
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 22 ≤ u ∧ u ≤ 24 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

-- PAIR.H4
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H4
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H4 = (
    let edge := fun x y : Fin 6 → Bool =>
      ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
    let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
      Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
      ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
        (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
        (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))) := rfl

-- C5.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    triangle → False) := rfl

-- C5.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    ¬triangle ∧ fork → False) := rfl

-- C5.H3
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    ¬triangle ∧ ¬fork → False) := rfl

-- C6.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    triangle → False) := rfl

-- C6.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    ¬triangle ∧ fork → False) := rfl

-- C6.H3
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 = (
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
    let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
      near u v ∧ near u w ∧ v ≠ w
    ¬triangle ∧ ¬fork → False) := rfl

-- C7.H1
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H1
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H1 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
      (∀ a, p (Fin.last 51) a = true)) := rfl

-- C7.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2
example : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 = (
    ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
        ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ a, p 0 a = false) ∧
      (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
      (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true)) := rfl
