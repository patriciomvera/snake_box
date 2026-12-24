import Region
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
def H3 : Prop :=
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
    1 ≤ min a c ∧ min a c ≤ 11 → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    1 ≤ min a c ∧ min a c ≤ 3 → False
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    4 ≤ min a c ∧ min a c ≤ 6 → False
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    7 ≤ min a c ∧ min a c ≤ 9 → False
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    10 ≤ min a c ∧ min a c ≤ 11 → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro A B C D s q inj rel root a b c d total hb hc seq ac le _ _ _ _ _ _ rank
  have h : (1 ≤ min a c ∧ min a c ≤ 3) ∨ (4 ≤ min a c ∧ min a c ≤ 6) ∨
      (7 ≤ min a c ∧ min a c ≤ 9) ∨ (10 ≤ min a c ∧ min a c ≤ 11) := by omega
  rcases h with h|h|h|h
  · exact A s q inj rel root a b c d total hb hc seq ac le h
  · exact B s q inj rel root a b c d total hb hc seq ac le h
  · exact C s q inj rel root a b c d total hb hc seq ac le h
  · exact D s q inj rel root a b c d total hb hc seq ac le h
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1.main
