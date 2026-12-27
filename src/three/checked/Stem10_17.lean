import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root17 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def list17 : List Nat := []
open SnakeForestSearch
theorem leaf17_0 :
    (extremalMasks literal6 10 25 7 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (excludeSite literal6 60 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_1 :
    (extremalMasks literal6 10 25 7 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (excludeSite literal6 63 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_2 :
    (extremalMasks literal6 10 25 7 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (excludeSite literal6 57 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_3 :
    (extremalMasks literal6 10 25 7 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (excludeSite literal6 53 root17.2)).all list17.contains = true := by
  decide +kernel
theorem cover17 :
    (extremalMasks literal6 10 25 8 root17.1 root17.2).all list17.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root17.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf17_0
  · exact leaf17_1
  · exact leaf17_2
  · exact leaf17_3
#print axioms cover17
end C3Rank10
