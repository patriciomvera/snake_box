import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root11 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def list11 : List Nat := []
open SnakeForestSearch
theorem leaf11_0 :
    (extremalMasks literal6 10 25 7 ⟨20,13816831949968244736,1079033995,5⟩
      (excludeSite literal6 20 root11.2)).all list11.contains = true := by
  decide +kernel
theorem leaf11_1 :
    (extremalMasks literal6 10 25 7 ⟨18,13816831949968244736,1078247563,5⟩
      (excludeSite literal6 18 root11.2)).all list11.contains = true := by
  decide +kernel
theorem leaf11_2 :
    (extremalMasks literal6 10 25 7 ⟨54,13816831949968244736,18014399587467403,6⟩
      (excludeSite literal6 54 root11.2)).all list11.contains = true := by
  decide +kernel
theorem cover11 :
    (extremalMasks literal6 10 25 8 root11.1 root11.2).all list11.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root11.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf11_0
  · exact leaf11_1
  · exact leaf11_2
#print axioms cover11
end C3Rank10
