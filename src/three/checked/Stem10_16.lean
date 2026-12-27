import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def list16 : List Nat := []
open SnakeForestSearch
theorem leaf16_0 :
    (extremalMasks literal6 10 25 7 ⟨20,16131717343381554176,540057739,5⟩
      (excludeSite literal6 20 root16.2)).all list16.contains = true := by
  decide +kernel
theorem leaf16_1 :
    (extremalMasks literal6 10 25 7 ⟨53,16131717343381554176,9007199793750155,6⟩
      (excludeSite literal6 53 root16.2)).all list16.contains = true := by
  decide +kernel
theorem cover16 :
    (extremalMasks literal6 10 25 8 root16.1 root16.2).all list16.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf16_0
  · exact leaf16_1
#print axioms cover16
end C3Rank10
