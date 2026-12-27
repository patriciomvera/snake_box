import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root16 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def list16 : List Nat := []
open SnakeForestSearch
theorem leaf16_0 :
    (extremalMasks literal6 12 25 5 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (excludeSite literal6 60 root16.2)).all list16.contains = true := by
  decide +kernel
theorem leaf16_1 :
    (extremalMasks literal6 12 25 5 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (excludeSite literal6 63 root16.2)).all list16.contains = true := by
  decide +kernel
theorem leaf16_2 :
    (extremalMasks literal6 12 25 5 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (excludeSite literal6 57 root16.2)).all list16.contains = true := by
  decide +kernel
theorem leaf16_3 :
    (extremalMasks literal6 12 25 5 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (excludeSite literal6 53 root16.2)).all list16.contains = true := by
  decide +kernel
theorem cover16 :
    (extremalMasks literal6 12 25 6 root16.1 root16.2).all list16.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root16.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf16_0
  · exact leaf16_1
  · exact leaf16_2
  · exact leaf16_3
#print axioms cover16
end C3Rank12
