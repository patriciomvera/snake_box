import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root27 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def list27 : List Nat := []
open SnakeForestSearch
theorem leaf27_0 :
    (extremalMasks literal6 12 25 5 ⟨58,8212163785926120448,864691130736869515,6⟩
      (excludeSite literal6 58 root27.2)).all list27.contains = true := by
  decide +kernel
theorem leaf27_1 :
    (extremalMasks literal6 12 25 5 ⟨57,8212163785926120448,720575942661013643,6⟩
      (excludeSite literal6 57 root27.2)).all list27.contains = true := by
  decide +kernel
theorem leaf27_2 :
    (extremalMasks literal6 12 25 5 ⟨51,8212163785926120448,578712554398843019,6⟩
      (excludeSite literal6 51 root27.2)).all list27.contains = true := by
  decide +kernel
theorem leaf27_3 :
    (extremalMasks literal6 12 25 5 ⟨43,8212163785926120448,576469550678179979,6⟩
      (excludeSite literal6 43 root27.2)).all list27.contains = true := by
  decide +kernel
theorem cover27 :
    (extremalMasks literal6 12 25 6 root27.1 root27.2).all list27.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root27.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf27_0
  · exact leaf27_1
  · exact leaf27_2
  · exact leaf27_3
#print axioms cover27
end C3Rank12
