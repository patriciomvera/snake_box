import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root23 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def list23 : List Nat := []
open SnakeForestSearch
theorem leaf23_0 :
    (extremalMasks literal6 12 25 5 ⟨20,6908380489690911744,2687533195,5⟩
      (excludeSite literal6 20 root23.2)).all list23.contains = true := by
  decide +kernel
theorem leaf23_1 :
    (extremalMasks literal6 12 25 5 ⟨53,6908380489690911744,9007201941225611,6⟩
      (excludeSite literal6 53 root23.2)).all list23.contains = true := by
  decide +kernel
theorem cover23 :
    (extremalMasks literal6 12 25 6 root23.1 root23.2).all list23.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root23.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf23_0
  · exact leaf23_1
#print axioms cover23
end C3Rank12
