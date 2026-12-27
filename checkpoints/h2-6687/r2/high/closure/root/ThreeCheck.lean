module
public import PublicSlice
import ApiThree

public theorem recheckThroughThree
    (h : ¬ ∃ (a : Fin 7) (p : Fin 52 → Fin 7 → Bool),
      (Function.Injective p ∧ ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = 4) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 :=
  throughThreeApplication h
#print axioms recheckThroughThree
