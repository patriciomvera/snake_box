import Families

/- Split by the existence of a fork on every projected axis.
   A fork consists of two distinct port pairs sharing a central port,
   each with a common neighbor in the six-dimensional projection. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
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
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)

def H2 : Prop :=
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
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  rintro missing present ⟨p,ord,start,counts,ends⟩
  exact missing ⟨p,ord,start,counts,ends,fun h => present ⟨p,ord,start,counts,ends,h⟩⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2
#check OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.main
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.main
