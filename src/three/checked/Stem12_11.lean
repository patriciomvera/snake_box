import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root11 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def list11 : List Nat := []
open SnakeForestSearch
theorem leaf11_0 :
    (extremalMasks literal6 12 25 5 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (excludeSite literal6 63 root11.2)).all list11.contains = true := by
  decide +kernel
theorem leaf11_1 :
    (extremalMasks literal6 12 25 5 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (excludeSite literal6 60 root11.2)).all list11.contains = true := by
  decide +kernel
theorem leaf11_2 :
    (extremalMasks literal6 12 25 5 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (excludeSite literal6 58 root11.2)).all list11.contains = true := by
  decide +kernel
theorem leaf11_3 :
    (extremalMasks literal6 12 25 5 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (excludeSite literal6 54 root11.2)).all list11.contains = true := by
  decide +kernel
theorem cover11 :
    (extremalMasks literal6 12 25 6 root11.1 root11.2).all list11.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root11.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf11_0
  · exact leaf11_1
  · exact leaf11_2
  · exact leaf11_3
#print axioms cover11
end C3Rank12
