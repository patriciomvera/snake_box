import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root12 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def list12 : List Nat := []
open SnakeForestSearch
theorem leaf12_0 :
    (collect 17 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (excludeSite literal6 63 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_1 :
    (collect 17 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (excludeSite literal6 60 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_2 :
    (collect 17 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (excludeSite literal6 58 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_3 :
    (collect 17 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (excludeSite literal6 54 root12.2)).all list12.contains = true := by
  decide +kernel
theorem cover12 :
    (collect 18 root12.1 root12.2).all list12.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root12.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf12_0
  · exact leaf12_1
  · exact leaf12_2
  · exact leaf12_3
#print axioms cover12
end C3Low
