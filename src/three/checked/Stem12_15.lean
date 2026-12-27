import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root15 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def list15 : List Nat := []
open SnakeForestSearch
theorem leaf15_0 :
    (extremalMasks literal6 12 25 5 ⟨20,16131717343381554176,540057739,5⟩
      (excludeSite literal6 20 root15.2)).all list15.contains = true := by
  decide +kernel
theorem leaf15_1 :
    (extremalMasks literal6 12 25 5 ⟨53,16131717343381554176,9007199793750155,6⟩
      (excludeSite literal6 53 root15.2)).all list15.contains = true := by
  decide +kernel
theorem cover15 :
    (extremalMasks literal6 12 25 6 root15.1 root15.2).all list15.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root15.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf15_0
  · exact leaf15_1
#print axioms cover15
end C3Rank12
