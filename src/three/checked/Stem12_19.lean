import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root19 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def list19 : List Nat := []
open SnakeForestSearch
theorem leaf19_0 :
    (extremalMasks literal6 12 25 5 ⟨20,4593530281186563072,3226501259,5⟩
      (excludeSite literal6 20 root19.2)).all list19.contains = true := by
  decide +kernel
theorem leaf19_1 :
    (extremalMasks literal6 12 25 5 ⟨18,4593530281186563072,3225714827,5⟩
      (excludeSite literal6 18 root19.2)).all list19.contains = true := by
  decide +kernel
theorem leaf19_2 :
    (extremalMasks literal6 12 25 5 ⟨54,4593530281186563072,18014401734934667,6⟩
      (excludeSite literal6 54 root19.2)).all list19.contains = true := by
  decide +kernel
theorem cover19 :
    (extremalMasks literal6 12 25 6 root19.1 root19.2).all list19.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root19.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf19_0
  · exact leaf19_1
  · exact leaf19_2
#print axioms cover19
end C3Rank12
