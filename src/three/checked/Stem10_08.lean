import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root08 : State × Nat := (⟨26,18446527969132544000,67159179,5⟩,18158297592829575168)
def list08 : List Nat := []
open SnakeForestSearch
theorem leaf08_0 :
    (extremalMasks literal6 10 25 7 ⟨27,18158297592829575168,201376907,5⟩
      (excludeSite literal6 27 root08.2)).all list08.contains = true := by
  decide +kernel
theorem leaf08_1 :
    (extremalMasks literal6 10 25 7 ⟨24,18158297592829575168,83936395,5⟩
      (excludeSite literal6 24 root08.2)).all list08.contains = true := by
  decide +kernel
theorem leaf08_2 :
    (extremalMasks literal6 10 25 7 ⟨18,18158297592829575168,67421323,5⟩
      (excludeSite literal6 18 root08.2)).all list08.contains = true := by
  decide +kernel
theorem leaf08_3 :
    (extremalMasks literal6 10 25 7 ⟨58,18158297592829575168,288230376218870923,6⟩
      (excludeSite literal6 58 root08.2)).all list08.contains = true := by
  decide +kernel
theorem cover08 :
    (extremalMasks literal6 10 25 8 root08.1 root08.2).all list08.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root08.1 = [⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf08_0
  · exact leaf08_1
  · exact leaf08_2
  · exact leaf08_3
#print axioms cover08
end C3Rank10
