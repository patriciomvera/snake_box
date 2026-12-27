import Split09
namespace C3Rank09
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def list07 : List Nat := [13935032405212844171, 14096562001510977675]
open SnakeForestSearch
theorem leaf07_0 :
    (extremalMasks literal6 9 25 8 ⟨29,17293593269630140416,805359755,5⟩
      (excludeSite literal6 29 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_1 :
    (extremalMasks literal6 9 25 8 ⟨24,17293593269630140416,285266059,5⟩
      (excludeSite literal6 24 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_2 :
    (extremalMasks literal6 9 25 8 ⟨20,17293593269630140416,269537419,5⟩
      (excludeSite literal6 20 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_3 :
    (extremalMasks literal6 9 25 8 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (excludeSite literal6 60 root07.2)).all list07.contains = true := by
  decide +kernel
theorem cover07 :
    (extremalMasks literal6 9 25 9 root07.1 root07.2).all list07.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf07_0
  · exact leaf07_1
  · exact leaf07_2
  · exact leaf07_3
#print axioms cover07
end C3Rank09
