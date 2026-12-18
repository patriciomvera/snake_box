import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root31 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def list31 : List Nat := []
open SnakeForestSearch
theorem leaf31_0 :
    (extremalMasks literal6 12 25 5 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (excludeSite literal6 54 root31.2)).all list31.contains = true := by
  decide +kernel
theorem leaf31_1 :
    (extremalMasks literal6 12 25 5 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (excludeSite literal6 53 root31.2)).all list31.contains = true := by
  decide +kernel
theorem leaf31_2 :
    (extremalMasks literal6 12 25 5 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (excludeSite literal6 51 root31.2)).all list31.contains = true := by
  decide +kernel
theorem cover31 :
    (extremalMasks literal6 12 25 6 root31.1 root31.2).all list31.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root31.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf31_0
  · exact leaf31_1
  · exact leaf31_2
#print axioms cover31
end C3Rank12
