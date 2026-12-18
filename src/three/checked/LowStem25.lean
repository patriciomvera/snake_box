import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root25 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def list25 : List Nat := []
open SnakeForestSearch
theorem leaf25_0 :
    (collect 17 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (excludeSite literal6 60 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_1 :
    (collect 17 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (excludeSite literal6 57 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_2 :
    (collect 17 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (excludeSite literal6 53 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_3 :
    (collect 17 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (excludeSite literal6 45 root25.2)).all list25.contains = true := by
  decide +kernel
theorem cover25 :
    (collect 18 root25.1 root25.2).all list25.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root25.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf25_0
  · exact leaf25_1
  · exact leaf25_2
  · exact leaf25_3
#print axioms cover25
end C3Low
