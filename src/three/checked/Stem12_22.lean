import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root22 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def list22 : List Nat := []
open SnakeForestSearch
theorem leaf22_0 :
    (extremalMasks literal6 12 25 5 ⟨24,6773272500854068224,2734719115,5⟩
      (excludeSite literal6 24 root22.2)).all list22.contains = true := by
  decide +kernel
theorem leaf22_1 :
    (extremalMasks literal6 12 25 5 ⟨57,6773272500854068224,144115190793797771,6⟩
      (excludeSite literal6 57 root22.2)).all list22.contains = true := by
  decide +kernel
theorem cover22 :
    (extremalMasks literal6 12 25 6 root22.1 root22.2).all list22.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root22.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf22_0
  · exact leaf22_1
#print axioms cover22
end C3Rank12
