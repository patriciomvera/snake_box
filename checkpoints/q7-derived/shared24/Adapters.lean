import Interior
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
def H2 : Prop :=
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
    a = 0 → False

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

def H4 : Prop :=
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
    a = 12 ∧ b = 12 ∧ c = 12 ∧ d = 12 → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
theorem adapt2 (done : ∀ {r : Nat}, (r = 0) → C3Banks.Ranked 24 r) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro s q inj rel _ a b c d total hb hc seq ac le _ _ _ _ _ _ rank
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
  exact done (r:=min a c) (by omega) p good win ac rfl (fun _ => le)
#print axioms adapt2
theorem adapt3 (done : ∀ {r : Nat}, (1 ≤ r ∧ r ≤ 11) → C3Banks.Ranked 24 r) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro s q inj rel _ a b c d total hb hc seq ac le _ _ _ _ _ _ rank
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
  exact done (r:=min a c) (by omega) p good win ac rfl (fun _ => le)
#print axioms adapt3
theorem adapt4 (done : ∀ {r : Nat}, (r = 12) → C3Banks.Ranked 24 r) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H4 := by
  intro s q inj rel _ a b c d total hb hc seq ac le _ _ _ _ _ _ rank
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
  exact done (r:=min a c) (by omega) p good win ac rfl (fun _ => le)
#print axioms adapt4
