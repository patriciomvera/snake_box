import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root12 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def list12 : List Nat := [16222893038657384587, 13953078826462654603, 13946323427021598859, 16222893090196992139, 13953078878002262155, 13946323478561206411, 13946246667366084747, 11640403658152390795, 11640474009716699275, 13946314819907137675, 13917050218422251659]
open SnakeForestSearch
theorem leaf12_0 :
    (extremalMasks literal6 12 25 5 ⟨30,17293628454002230272,1342222475,5⟩
      (excludeSite literal6 30 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_1 :
    (extremalMasks literal6 12 25 5 ⟨24,17293628454002230272,285257867,5⟩
      (excludeSite literal6 24 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_2 :
    (extremalMasks literal6 12 25 5 ⟨20,17293628454002230272,269529227,5⟩
      (excludeSite literal6 20 root12.2)).all list12.contains = true := by
  decide +kernel
theorem leaf12_3 :
    (extremalMasks literal6 12 25 5 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (excludeSite literal6 60 root12.2)).all list12.contains = true := by
  decide +kernel
theorem cover12 :
    (extremalMasks literal6 12 25 6 root12.1 root12.2).all list12.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root12.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf12_0
  · exact leaf12_1
  · exact leaf12_2
  · exact leaf12_3
#print axioms cover12
end C3Rank12
