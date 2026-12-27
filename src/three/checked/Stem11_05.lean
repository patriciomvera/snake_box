import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def list05 : List Nat := []
open SnakeForestSearch
theorem leaf05_0 :
    (extremalMasks literal6 11 25 6 ⟨27,13546756434786525184,1275085003,5⟩
      (excludeSite literal6 27 root05.2)).all list05.contains = true := by
  decide +kernel
theorem leaf05_1 :
    (extremalMasks literal6 11 25 6 ⟨24,13546756434786525184,1157644491,5⟩
      (excludeSite literal6 24 root05.2)).all list05.contains = true := by
  decide +kernel
theorem leaf05_2 :
    (extremalMasks literal6 11 25 6 ⟨18,13546756434786525184,1141129419,5⟩
      (excludeSite literal6 18 root05.2)).all list05.contains = true := by
  decide +kernel
theorem leaf05_3 :
    (extremalMasks literal6 11 25 6 ⟨58,13546756434786525184,288230377292579019,6⟩
      (excludeSite literal6 58 root05.2)).all list05.contains = true := by
  decide +kernel
theorem cover05 :
    (extremalMasks literal6 11 25 7 root05.1 root05.2).all list05.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root05.1 = [⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf05_0
  · exact leaf05_1
  · exact leaf05_2
  · exact leaf05_3
#print axioms cover05
end C3Rank11
