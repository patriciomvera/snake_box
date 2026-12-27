import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def list01 : List Nat := []
open SnakeForestSearch
theorem leaf01_0 :
    (extremalMasks literal6 10 25 7 ⟨29,17293733734383878144,805327051,5⟩
      (excludeSite literal6 29 root01.2)).all list01.contains = true := by
  decide +kernel
theorem leaf01_1 :
    (extremalMasks literal6 10 25 7 ⟨24,17293733734383878144,285233355,5⟩
      (excludeSite literal6 24 root01.2)).all list01.contains = true := by
  decide +kernel
theorem leaf01_2 :
    (extremalMasks literal6 10 25 7 ⟨20,17293733734383878144,269504715,5⟩
      (excludeSite literal6 20 root01.2)).all list01.contains = true := by
  decide +kernel
theorem leaf01_3 :
    (extremalMasks literal6 10 25 7 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (excludeSite literal6 60 root01.2)).all list01.contains = true := by
  decide +kernel
theorem cover01 :
    (extremalMasks literal6 10 25 8 root01.1 root01.2).all list01.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root01.1 = [⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf01_0
  · exact leaf01_1
  · exact leaf01_2
  · exact leaf01_3
#print axioms cover01
end C3Rank10
