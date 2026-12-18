import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root10 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def list10 : List Nat := []
open SnakeForestSearch
theorem leaf10_0 :
    (extremalMasks literal6 11 25 6 ⟨27,13546615972176068608,1275117707,5⟩
      (excludeSite literal6 27 root10.2)).all list10.contains = true := by
  decide +kernel
theorem leaf10_1 :
    (extremalMasks literal6 11 25 6 ⟨24,13546615972176068608,1157677195,5⟩
      (excludeSite literal6 24 root10.2)).all list10.contains = true := by
  decide +kernel
theorem leaf10_2 :
    (extremalMasks literal6 11 25 6 ⟨18,13546615972176068608,1141162123,5⟩
      (excludeSite literal6 18 root10.2)).all list10.contains = true := by
  decide +kernel
theorem leaf10_3 :
    (extremalMasks literal6 11 25 6 ⟨58,13546615972176068608,288230377292611723,6⟩
      (excludeSite literal6 58 root10.2)).all list10.contains = true := by
  decide +kernel
theorem cover10 :
    (extremalMasks literal6 11 25 7 root10.1 root10.2).all list10.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root10.1 = [⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf10_0
  · exact leaf10_1
  · exact leaf10_2
  · exact leaf10_3
#print axioms cover10
end C3Rank11
