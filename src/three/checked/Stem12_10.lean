import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root10 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def list10 : List Nat := []
open SnakeForestSearch
theorem leaf10_0 :
    (extremalMasks literal6 12 25 5 ⟨20,13816831949968244736,1079033995,5⟩
      (excludeSite literal6 20 root10.2)).all list10.contains = true := by
  decide +kernel
theorem leaf10_1 :
    (extremalMasks literal6 12 25 5 ⟨18,13816831949968244736,1078247563,5⟩
      (excludeSite literal6 18 root10.2)).all list10.contains = true := by
  decide +kernel
theorem leaf10_2 :
    (extremalMasks literal6 12 25 5 ⟨54,13816831949968244736,18014399587467403,6⟩
      (excludeSite literal6 54 root10.2)).all list10.contains = true := by
  decide +kernel
theorem cover10 :
    (extremalMasks literal6 12 25 6 root10.1 root10.2).all list10.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root10.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf10_0
  · exact leaf10_1
  · exact leaf10_2
#print axioms cover10
end C3Rank12
