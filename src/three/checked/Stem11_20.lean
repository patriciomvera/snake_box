import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root20 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def list20 : List Nat := []
open SnakeForestSearch
theorem leaf20_0 :
    (extremalMasks literal6 11 25 6 ⟨20,4593530281186563072,3226501259,5⟩
      (excludeSite literal6 20 root20.2)).all list20.contains = true := by
  decide +kernel
theorem leaf20_1 :
    (extremalMasks literal6 11 25 6 ⟨18,4593530281186563072,3225714827,5⟩
      (excludeSite literal6 18 root20.2)).all list20.contains = true := by
  decide +kernel
theorem leaf20_2 :
    (extremalMasks literal6 11 25 6 ⟨54,4593530281186563072,18014401734934667,6⟩
      (excludeSite literal6 54 root20.2)).all list20.contains = true := by
  decide +kernel
theorem cover20 :
    (extremalMasks literal6 11 25 7 root20.1 root20.2).all list20.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root20.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf20_0
  · exact leaf20_1
  · exact leaf20_2
#print axioms cover20
end C3Rank11
