import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root30 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def list30 : List Nat := []
open SnakeForestSearch
theorem leaf30_0 :
    (extremalMasks literal6 12 25 5 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (excludeSite literal6 58 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_1 :
    (extremalMasks literal6 12 25 5 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (excludeSite literal6 57 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_2 :
    (extremalMasks literal6 12 25 5 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (excludeSite literal6 51 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_3 :
    (extremalMasks literal6 12 25 5 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (excludeSite literal6 43 root30.2)).all list30.contains = true := by
  decide +kernel
theorem cover30 :
    (extremalMasks literal6 12 25 6 root30.1 root30.2).all list30.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root30.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf30_0
  · exact leaf30_1
  · exact leaf30_2
  · exact leaf30_3
#print axioms cover30
end C3Rank12
