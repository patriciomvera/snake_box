import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def list16 : List Nat := [15098896592720404619, 13946256563090268299, 13946274017837359243]
open SnakeForestSearch
theorem leaf16_0 :
    (collect 17 ⟨20,16131717343381554176,540057739,5⟩
      (excludeSite literal6 20 root16.2)).all list16.contains = true := by
  decide +kernel
theorem leaf16_1 :
    (collect 17 ⟨53,16131717343381554176,9007199793750155,6⟩
      (excludeSite literal6 53 root16.2)).all list16.contains = true := by
  decide +kernel
theorem cover16 :
    (collect 18 root16.1 root16.2).all list16.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf16_0
  · exact leaf16_1
#print axioms cover16
end C3Low
