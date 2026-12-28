import Lean
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
theorem donorSet : ∃ t : Array (List Nat), t = #[[0, 12, 48, 7],[0, 12, 48, 21],[0, 40, 48, 7, 11, 13],[0, 40, 48, 7, 11, 19],[0, 40, 48, 7, 11, 24],[0, 40, 48, 7, 11, 31],[0, 40, 48, 7, 11, 33],[0, 40, 48, 7, 11, 35],[0, 40, 48, 7, 11, 36],[0, 40, 48, 7, 11, 47],[0, 40, 48, 7, 24, 31],[0, 40, 48, 7, 24, 59],[0, 40, 48, 7, 25, 31],[0, 40, 48, 7, 25, 33],[0, 40, 48, 7, 25, 34],[0, 40, 48, 7, 31, 33],[0, 40, 48, 7, 31, 47],[0, 40, 48, 7, 31, 59],[0, 40, 48, 7, 33, 34],[0, 40, 48, 7, 33, 38],[0, 40, 48, 7, 33, 62],[0, 40, 48, 7, 35, 37],[0, 40, 48, 7, 47, 55],[0, 40, 48, 9, 17, 24],[0, 40, 48, 9, 17, 57],[0, 40, 48, 9, 24, 55],[0, 40, 48, 9, 31, 55],[0, 40, 48, 11, 13, 14],[0, 40, 48, 11, 13, 24],[0, 40, 48, 11, 13, 31],[0, 40, 48, 11, 13, 33],[0, 40, 48, 11, 19, 24],[0, 40, 48, 11, 19, 25],[0, 40, 48, 11, 19, 33],[0, 40, 48, 11, 19, 35],[0, 40, 48, 11, 19, 59],[0, 40, 48, 11, 21, 24],[0, 40, 48, 11, 21, 31],[0, 40, 48, 11, 21, 33],[0, 40, 48, 11, 25, 26],[0, 40, 48, 11, 25, 33],[0, 40, 48, 11, 28, 31],[0, 40, 48, 11, 31, 33],[0, 40, 48, 11, 33, 34],[0, 40, 48, 11, 33, 38],[0, 40, 48, 25, 26, 28],[0, 40, 48, 25, 31, 33],[0, 40, 48, 25, 33, 38],[0, 40, 48, 33, 31, 34],[0, 40, 48, 33, 31, 38],[0, 40, 48, 33, 34, 36]] := ⟨_,rfl⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
theorem probe0 (d : List Nat) (j : Fin 51) (e : j.val=0) (sub : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d) : ([0,12,48,7] : List Nat) ⊆ d := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet] at sub
  have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[0]?.getD []) = [0,12,48,7] := by
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
    decide +kernel
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet] at eq
  rw [e,eq] at sub
  have h : ([0,12,48,7] : List Nat) ⊆ d := sub
  exact h
#print axioms probe0
theorem probe1 (d : List Nat) (j : Fin 51) (e : j.val=1) (sub : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d) : ([0,12,48,21] : List Nat) ⊆ d := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet] at sub
  have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[1]?.getD []) = [0,12,48,21] := by
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
    decide +kernel
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet] at eq
  rw [e,eq] at sub
  have h : ([0,12,48,21] : List Nat) ⊆ d := sub
  exact h
#print axioms probe1
