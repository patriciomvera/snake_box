import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root14 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def list14 : List Nat := []
open SnakeForestSearch
theorem leaf14_0 :
    (collect 17 ⟨30,14987803036938929152,1879089291,5⟩
      (excludeSite literal6 30 root14.2)).all list14.contains = true := by
  decide +kernel
theorem leaf14_1 :
    (collect 17 ⟨24,14987803036938929152,822124683,5⟩
      (excludeSite literal6 24 root14.2)).all list14.contains = true := by
  decide +kernel
theorem leaf14_2 :
    (collect 17 ⟨20,14987803036938929152,806396043,5⟩
      (excludeSite literal6 20 root14.2)).all list14.contains = true := by
  decide +kernel
theorem leaf14_3 :
    (collect 17 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (excludeSite literal6 60 root14.2)).all list14.contains = true := by
  decide +kernel
theorem cover14 :
    (collect 18 root14.1 root14.2).all list14.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root14.1 = [⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf14_0
  · exact leaf14_1
  · exact leaf14_2
  · exact leaf14_3
#print axioms cover14
end C3Low
