import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root19 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def list19 : List Nat := []
open SnakeForestSearch
theorem leaf19_0 :
    (extremalMasks literal6 11 25 6 ⟨24,4323314303528603648,3305144459,5⟩
      (excludeSite literal6 24 root19.2)).all list19.contains = true := by
  decide +kernel
theorem leaf19_1 :
    (extremalMasks literal6 11 25 6 ⟨18,4323314303528603648,3288629387,5⟩
      (excludeSite literal6 18 root19.2)).all list19.contains = true := by
  decide +kernel
theorem leaf19_2 :
    (extremalMasks literal6 11 25 6 ⟨10,4323314303528603648,3288368267,5⟩
      (excludeSite literal6 10 root19.2)).all list19.contains = true := by
  decide +kernel
theorem leaf19_3 :
    (extremalMasks literal6 11 25 6 ⟨58,4323314303528603648,288230379440078987,6⟩
      (excludeSite literal6 58 root19.2)).all list19.contains = true := by
  decide +kernel
theorem cover19 :
    (extremalMasks literal6 11 25 7 root19.1 root19.2).all list19.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root19.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf19_0
  · exact leaf19_1
  · exact leaf19_2
  · exact leaf19_3
#print axioms cover19
end C3Rank11
