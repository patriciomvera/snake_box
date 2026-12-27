import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root32 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def list32 : List Nat := []
open SnakeForestSearch
theorem leaf32_0 :
    (extremalMasks literal6 11 25 6 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (excludeSite literal6 54 root32.2)).all list32.contains = true := by
  decide +kernel
theorem leaf32_1 :
    (extremalMasks literal6 11 25 6 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (excludeSite literal6 53 root32.2)).all list32.contains = true := by
  decide +kernel
theorem leaf32_2 :
    (extremalMasks literal6 11 25 6 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (excludeSite literal6 51 root32.2)).all list32.contains = true := by
  decide +kernel
theorem cover32 :
    (extremalMasks literal6 11 25 7 root32.1 root32.2).all list32.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root32.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf32_0
  · exact leaf32_1
  · exact leaf32_2
#print axioms cover32
end C3Rank11
