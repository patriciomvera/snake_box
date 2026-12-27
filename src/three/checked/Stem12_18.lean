import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root18 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def list18 : List Nat := []
open SnakeForestSearch
theorem leaf18_0 :
    (extremalMasks literal6 12 25 5 ⟨24,4323314303528603648,3305144459,5⟩
      (excludeSite literal6 24 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_1 :
    (extremalMasks literal6 12 25 5 ⟨18,4323314303528603648,3288629387,5⟩
      (excludeSite literal6 18 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_2 :
    (extremalMasks literal6 12 25 5 ⟨10,4323314303528603648,3288368267,5⟩
      (excludeSite literal6 10 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_3 :
    (extremalMasks literal6 12 25 5 ⟨58,4323314303528603648,288230379440078987,6⟩
      (excludeSite literal6 58 root18.2)).all list18.contains = true := by
  decide +kernel
theorem cover18 :
    (extremalMasks literal6 12 25 6 root18.1 root18.2).all list18.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root18.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf18_0
  · exact leaf18_1
  · exact leaf18_2
  · exact leaf18_3
#print axioms cover18
end C3Rank12
