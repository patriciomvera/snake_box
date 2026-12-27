module
public import Residual
import BatchYJoin
import BatchY1
import BatchY2
import BatchY3
import BatchY4
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
public theorem sevenRepeated : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 :=
  apply_sevenRepeated pair24a7 pair24a9 pair24a11 pair36a7 pair36a13 pair36a33 pair20a7 pair20a13 pair20a19 pair20a25 pair60a7 pair60a21
#oma_guard proof sevenRepeated OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2
#print axioms sevenRepeated
public theorem sevenDistinct : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 :=
  apply_sevenDistinct pair24a7 pair24a9 pair24a11 pair36a7 pair36a13 pair36a33 pair20a7 pair20a13 pair20a19 pair20a25 pair60a7 pair60a21
#oma_guard proof sevenDistinct OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2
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
