import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def list24 : List Nat := []
open SnakeForestSearch
theorem leaf24_0 :
    (extremalMasks literal6 11 25 6 ⟨20,6908380489690911744,2687533195,5⟩
      (excludeSite literal6 20 root24.2)).all list24.contains = true := by
  decide +kernel
theorem leaf24_1 :
    (extremalMasks literal6 11 25 6 ⟨53,6908380489690911744,9007201941225611,6⟩
      (excludeSite literal6 53 root24.2)).all list24.contains = true := by
  decide +kernel
theorem cover24 :
    (extremalMasks literal6 11 25 7 root24.1 root24.2).all list24.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf24_0
  · exact leaf24_1
#print axioms cover24
end C3Rank11
