import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def list04 : List Nat := []
open SnakeForestSearch
theorem leaf04_0 :
    (extremalMasks literal6 11 25 6 ⟨29,12682065305927950336,1879064779,5⟩
      (excludeSite literal6 29 root04.2)).all list04.contains = true := by
  decide +kernel
theorem leaf04_1 :
    (extremalMasks literal6 11 25 6 ⟨24,12682065305927950336,1358971083,5⟩
      (excludeSite literal6 24 root04.2)).all list04.contains = true := by
  decide +kernel
theorem leaf04_2 :
    (extremalMasks literal6 11 25 6 ⟨20,12682065305927950336,1343242443,5⟩
      (excludeSite literal6 20 root04.2)).all list04.contains = true := by
  decide +kernel
theorem leaf04_3 :
    (extremalMasks literal6 11 25 6 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (excludeSite literal6 60 root04.2)).all list04.contains = true := by
  decide +kernel
theorem cover04 :
    (extremalMasks literal6 11 25 7 root04.1 root04.2).all list04.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root04.1 = [⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf04_0
  · exact leaf04_1
  · exact leaf04_2
  · exact leaf04_3
#print axioms cover04
end C3Rank11
