import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def list06 : List Nat := []
open SnakeForestSearch
theorem leaf06_0 :
    (extremalMasks literal6 10 25 7 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (excludeSite literal6 63 root06.2)).all list06.contains = true := by
  decide +kernel
theorem leaf06_1 :
    (extremalMasks literal6 10 25 7 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (excludeSite literal6 60 root06.2)).all list06.contains = true := by
  decide +kernel
theorem leaf06_2 :
    (extremalMasks literal6 10 25 7 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (excludeSite literal6 58 root06.2)).all list06.contains = true := by
  decide +kernel
theorem leaf06_3 :
    (extremalMasks literal6 10 25 7 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (excludeSite literal6 54 root06.2)).all list06.contains = true := by
  decide +kernel
theorem cover06 :
    (extremalMasks literal6 10 25 8 root06.1 root06.2).all list06.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root06.1 = [⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf06_0
  · exact leaf06_1
  · exact leaf06_2
  · exact leaf06_3
#print axioms cover06
end C3Rank10
