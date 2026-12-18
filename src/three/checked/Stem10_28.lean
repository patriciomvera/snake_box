import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root28 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def list28 : List Nat := []
open SnakeForestSearch
theorem leaf28_0 :
    (extremalMasks literal6 10 25 7 ⟨58,8212163785926120448,864691130736869515,6⟩
      (excludeSite literal6 58 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_1 :
    (extremalMasks literal6 10 25 7 ⟨57,8212163785926120448,720575942661013643,6⟩
      (excludeSite literal6 57 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_2 :
    (extremalMasks literal6 10 25 7 ⟨51,8212163785926120448,578712554398843019,6⟩
      (excludeSite literal6 51 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_3 :
    (extremalMasks literal6 10 25 7 ⟨43,8212163785926120448,576469550678179979,6⟩
      (excludeSite literal6 43 root28.2)).all list28.contains = true := by
  decide +kernel
theorem cover28 :
    (extremalMasks literal6 10 25 8 root28.1 root28.2).all list28.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root28.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf28_0
  · exact leaf28_1
  · exact leaf28_2
  · exact leaf28_3
#print axioms cover28
end C3Rank10
