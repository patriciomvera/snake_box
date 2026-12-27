module
public import Lean
import CheckedJoins
import FinalSeven

#check Higher.seven_crossings_impossible
#print axioms Higher.seven_crossings_impossible

public theorem sevenRepeated : (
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
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := (ofSeven Higher.seven_crossings_impossible).1
public theorem sevenDistinct : (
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
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) := (ofSeven Higher.seven_crossings_impossible).2

#oma_guard proof sevenRepeated OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2
#oma_guard proof sevenDistinct OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2
#print axioms sevenRepeated
#print axioms sevenDistinct

public theorem sevenMinimum : (
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (c 0 = 7 ∧ (∃ a b : Fin 7, ∀ i, c i = 7 + (if i = a then 1 else 0) + (if i = b then 1 else 0))))) :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.main
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.main repeatedMissing sevenRepeated)
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.main distinctMissing sevenDistinct)
#oma_guard proof sevenMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3
#print axioms sevenMinimum
