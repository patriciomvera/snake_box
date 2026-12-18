import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root21 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def list21 : List Nat := []
open SnakeForestSearch
theorem leaf21_0 :
    (extremalMasks literal6 12 25 5 ⟨24,5764466184322024448,2969600139,5⟩
      (excludeSite literal6 24 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_1 :
    (extremalMasks literal6 12 25 5 ⟨20,5764466184322024448,2953871499,5⟩
      (excludeSite literal6 20 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_2 :
    (extremalMasks literal6 12 25 5 ⟨12,5764466184322024448,2952827019,5⟩
      (excludeSite literal6 12 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_3 :
    (extremalMasks literal6 12 25 5 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (excludeSite literal6 60 root21.2)).all list21.contains = true := by
  decide +kernel
theorem cover21 :
    (extremalMasks literal6 12 25 6 root21.1 root21.2).all list21.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root21.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf21_0
  · exact leaf21_1
  · exact leaf21_2
  · exact leaf21_3
#print axioms cover21
end C3Rank12
