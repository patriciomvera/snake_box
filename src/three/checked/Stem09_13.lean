import Split09
namespace C3Rank09
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root13 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def list13 : List Nat := [13953641827953586315, 16223456040148316299, 13917613168373575819, 14096562001510969483]
open SnakeForestSearch
theorem leaf13_0 :
    (extremalMasks literal6 9 25 8 ⟨30,17293628454002230272,1342222475,5⟩
      (excludeSite literal6 30 root13.2)).all list13.contains = true := by
  decide +kernel
theorem leaf13_1 :
    (extremalMasks literal6 9 25 8 ⟨24,17293628454002230272,285257867,5⟩
      (excludeSite literal6 24 root13.2)).all list13.contains = true := by
  decide +kernel
theorem leaf13_2 :
    (extremalMasks literal6 9 25 8 ⟨20,17293628454002230272,269529227,5⟩
      (excludeSite literal6 20 root13.2)).all list13.contains = true := by
  decide +kernel
theorem leaf13_3 :
    (extremalMasks literal6 9 25 8 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (excludeSite literal6 60 root13.2)).all list13.contains = true := by
  decide +kernel
theorem cover13 :
    (extremalMasks literal6 9 25 9 root13.1 root13.2).all list13.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root13.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf13_0
  · exact leaf13_1
  · exact leaf13_2
  · exact leaf13_3
#print axioms cover13
end C3Rank09
