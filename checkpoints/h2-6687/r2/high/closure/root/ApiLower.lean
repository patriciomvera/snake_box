module
public import Lean
import LowClosed

#check OMA.solution
#print axioms OMA.solution

public theorem lowerMinimum : (
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (2 ≤ c 0 ∧ c 0 ≤ 4))) :=
  OMA.solution
#oma_guard proof lowerMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1
#print axioms lowerMinimum
