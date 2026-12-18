import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root25 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def list25 : List Nat := []
open SnakeForestSearch
theorem leaf25_0 :
    (extremalMasks literal6 12 25 5 ⟨24,8358539569891643392,2365620363,5⟩
      (excludeSite literal6 24 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_1 :
    (extremalMasks literal6 12 25 5 ⟨18,8358539569891643392,2349105291,5⟩
      (excludeSite literal6 18 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_2 :
    (extremalMasks literal6 12 25 5 ⟨10,8358539569891643392,2348844171,5⟩
      (excludeSite literal6 10 root25.2)).all list25.contains = true := by
  decide +kernel
theorem leaf25_3 :
    (extremalMasks literal6 12 25 5 ⟨58,8358539569891643392,288230378500554891,6⟩
      (excludeSite literal6 58 root25.2)).all list25.contains = true := by
  decide +kernel
theorem cover25 :
    (extremalMasks literal6 12 25 6 root25.1 root25.2).all list25.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root25.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf25_0
  · exact leaf25_1
  · exact leaf25_2
  · exact leaf25_3
#print axioms cover25
end C3Rank12
