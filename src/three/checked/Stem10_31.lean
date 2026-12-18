import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root31 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def list31 : List Nat := []
open SnakeForestSearch
theorem leaf31_0 :
    (extremalMasks literal6 10 25 7 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (excludeSite literal6 58 root31.2)).all list31.contains = true := by
  decide +kernel
theorem leaf31_1 :
    (extremalMasks literal6 10 25 7 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (excludeSite literal6 57 root31.2)).all list31.contains = true := by
  decide +kernel
theorem leaf31_2 :
    (extremalMasks literal6 10 25 7 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (excludeSite literal6 51 root31.2)).all list31.contains = true := by
  decide +kernel
theorem leaf31_3 :
    (extremalMasks literal6 10 25 7 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (excludeSite literal6 43 root31.2)).all list31.contains = true := by
  decide +kernel
theorem cover31 :
    (extremalMasks literal6 10 25 8 root31.1 root31.2).all list31.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root31.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf31_0
  · exact leaf31_1
  · exact leaf31_2
  · exact leaf31_3
#print axioms cover31
end C3Rank10
