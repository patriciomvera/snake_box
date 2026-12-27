import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root22 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def list22 : List Nat := []
open SnakeForestSearch
theorem leaf22_0 :
    (extremalMasks literal6 11 25 6 ⟨24,5764466184322024448,2969600139,5⟩
      (excludeSite literal6 24 root22.2)).all list22.contains = true := by
  decide +kernel
theorem leaf22_1 :
    (extremalMasks literal6 11 25 6 ⟨20,5764466184322024448,2953871499,5⟩
      (excludeSite literal6 20 root22.2)).all list22.contains = true := by
  decide +kernel
theorem leaf22_2 :
    (extremalMasks literal6 11 25 6 ⟨12,5764466184322024448,2952827019,5⟩
      (excludeSite literal6 12 root22.2)).all list22.contains = true := by
  decide +kernel
theorem leaf22_3 :
    (extremalMasks literal6 11 25 6 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (excludeSite literal6 60 root22.2)).all list22.contains = true := by
  decide +kernel
theorem cover22 :
    (extremalMasks literal6 11 25 7 root22.1 root22.2).all list22.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root22.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf22_0
  · exact leaf22_1
  · exact leaf22_2
  · exact leaf22_3
#print axioms cover22
end C3Rank11
