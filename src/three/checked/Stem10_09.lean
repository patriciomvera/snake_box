import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root09 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def list09 : List Nat := []
open SnakeForestSearch
theorem leaf09_0 :
    (extremalMasks literal6 10 25 7 ⟨29,12681924843317493760,1879097483,5⟩
      (excludeSite literal6 29 root09.2)).all list09.contains = true := by
  decide +kernel
theorem leaf09_1 :
    (extremalMasks literal6 10 25 7 ⟨24,12681924843317493760,1359003787,5⟩
      (excludeSite literal6 24 root09.2)).all list09.contains = true := by
  decide +kernel
theorem leaf09_2 :
    (extremalMasks literal6 10 25 7 ⟨20,12681924843317493760,1343275147,5⟩
      (excludeSite literal6 20 root09.2)).all list09.contains = true := by
  decide +kernel
theorem leaf09_3 :
    (extremalMasks literal6 10 25 7 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (excludeSite literal6 60 root09.2)).all list09.contains = true := by
  decide +kernel
theorem cover09 :
    (extremalMasks literal6 10 25 8 root09.1 root09.2).all list09.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root09.1 = [⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf09_0
  · exact leaf09_1
  · exact leaf09_2
  · exact leaf09_3
#print axioms cover09
end C3Rank10
