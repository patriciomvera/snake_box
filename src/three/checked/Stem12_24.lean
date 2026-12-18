import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root24 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def list24 : List Nat := []
open SnakeForestSearch
theorem leaf24_0 :
    (extremalMasks literal6 12 25 5 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (excludeSite literal6 60 root24.2)).all list24.contains = true := by
  decide +kernel
theorem leaf24_1 :
    (extremalMasks literal6 12 25 5 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (excludeSite literal6 57 root24.2)).all list24.contains = true := by
  decide +kernel
theorem leaf24_2 :
    (extremalMasks literal6 12 25 5 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (excludeSite literal6 53 root24.2)).all list24.contains = true := by
  decide +kernel
theorem leaf24_3 :
    (extremalMasks literal6 12 25 5 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (excludeSite literal6 45 root24.2)).all list24.contains = true := by
  decide +kernel
theorem cover24 :
    (extremalMasks literal6 12 25 6 root24.1 root24.2).all list24.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root24.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf24_0
  · exact leaf24_1
  · exact leaf24_2
  · exact leaf24_3
#print axioms cover24
end C3Rank12
