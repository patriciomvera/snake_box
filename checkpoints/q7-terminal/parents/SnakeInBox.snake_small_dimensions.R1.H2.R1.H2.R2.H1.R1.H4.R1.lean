import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/- Truncate a counterexample to 27 edges, put its longer component
   first, and translate both paths by the initial vertex of that component.
   The last range includes a possible singleton second component. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 14 ≤ u ∧ u ≤ 17 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 18 ≤ u ∧ u ≤ 21 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 22 ≤ u ∧ u ≤ 24 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H4 := by
  intro s₁ s₂ s₃ s₄
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  have oriented (a c : Nat) (l : Fin (a+1) → Fin 6 → Bool)
      (r : Fin (c+1) → Fin 6 → Bool)
      (hl : ord a l) (hr : ord c r)
      (sep : ∀ i j, l i ≠ r j ∧ ¬ edge (l i) (r j)) (long : c ≤ a) :
      a + c ≤ 26 := by
    apply Classical.byContradiction
    intro hTooLong
    let u := min 27 a
    let v := 27 - u
    have upl : u ≤ a := by dsimp [u]; omega
    have vpr : v ≤ c := by dsimp [v,u]; omega
    have length : u + v = 27 := by dsimp [v,u]; omega
    have range : 14 ≤ u ∧ u ≤ 27 := by dsimp [u]; omega
    let shift := fun (w : Fin 6 → Bool) (k : Fin 6) => w k != l 0 k
    have eq (w z : Fin 6 → Bool) (k : Fin 6) : shift w k = shift z k ↔ w k = z k := by
      dsimp [shift]
      cases w k <;> cases z k <;> cases l 0 k <;> decide
    have inj : Function.Injective shift := by
      intro w z h
      funext k
      exact (eq w z k).mp (congrFun h k)
    have iso (w z : Fin 6 → Bool) : edge (shift w) (shift z) ↔ edge w z := by
      simp only [edge, ne_eq, eq]
    have shorten (n m : Nat) (w : Fin (n+1) → Fin 6 → Bool)
        (ok : ord n w) (h : m ≤ n) :
        ord m (fun i => shift (w ⟨i.val,by omega⟩)) := by
      constructor
      · intro i j e
        exact Fin.ext (congrArg (@Fin.val (n+1)) (ok.1 (inj e)))
      · intro i j
        exact (iso _ _).trans (ok.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩)
    let x := fun i : Fin (u+1) => shift (l ⟨i.val,by omega⟩)
    let y := fun j : Fin (v+1) => shift (r ⟨j.val,by omega⟩)
    have zero (k : Fin 6) : x 0 k = false := by
      change (l 0 k != l 0 k) = false
      simp
    have pair : ∃ (f : Fin (u+1) → Fin 6 → Bool) (g : Fin (v+1) → Fin 6 → Bool),
        (∀ k, f 0 k = false) ∧ ord u f ∧ ord v g ∧
        (∀ i j, f i ≠ g j ∧ ¬ edge (f i) (g j)) := by
      refine ⟨x,y,zero,shorten a u l hl upl,shorten c v r hr vpr,?_⟩
      intro i j
      have no := sep ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
      exact ⟨fun h => no.1 (inj h), fun h => no.2 ((iso _ _).mp h)⟩
    rcases (show u ≤ 17 ∨ (18 ≤ u ∧ u ≤ 21) ∨ (22 ≤ u ∧ u ≤ 24) ∨ 25 ≤ u
        by omega) with h | h | h | h
    · exact s₁ u v length ⟨range.1,h⟩ pair
    · exact s₂ u v length h pair
    · exact s₃ u v length h pair
    · exact s₄ u v length ⟨h,range.2⟩ pair
  intro a c l r hl hr sep
  by_cases h : c ≤ a
  · exact oriented a c l r hl hr sep h
  · have rev (j) (i) : r j ≠ l i ∧ ¬ edge (r j) (l i) := by
      refine ⟨fun e => (sep i j).1 e.symm, ?_⟩
      rintro ⟨k,ne,same⟩
      exact (sep i j).2 ⟨k,Ne.symm ne,fun t ht => (same t ht).symm⟩
    rw [Nat.add_comm]
    exact oriented c a r l hr hl rev (by omega)

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1
