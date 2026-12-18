import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def list03 : List Nat := []
open SnakeForestSearch
theorem leaf03_0 :
    (collect 17 ⟨29,4611614773563629568,3758112971,5⟩
      (excludeSite literal6 29 root03.2)).all list03.contains = true := by
  decide +kernel
theorem leaf03_1 :
    (collect 17 ⟨27,4611614773563629568,3355459787,5⟩
      (excludeSite literal6 27 root03.2)).all list03.contains = true := by
  decide +kernel
theorem leaf03_2 :
    (collect 17 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (excludeSite literal6 63 root03.2)).all list03.contains = true := by
  decide +kernel
theorem cover03 :
    (collect 18 root03.1 root03.2).all list03.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root03.1 = [⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf03_0
  · exact leaf03_1
  · exact leaf03_2
#print axioms cover03
end C3Low
