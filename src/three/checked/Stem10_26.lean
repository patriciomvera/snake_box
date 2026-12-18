import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root26 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def list26 : List Nat := []
open SnakeForestSearch
theorem leaf26_0 :
    (extremalMasks literal6 10 25 7 ⟨24,8358539569891643392,2365620363,5⟩
      (excludeSite literal6 24 root26.2)).all list26.contains = true := by
  decide +kernel
theorem leaf26_1 :
    (extremalMasks literal6 10 25 7 ⟨18,8358539569891643392,2349105291,5⟩
      (excludeSite literal6 18 root26.2)).all list26.contains = true := by
  decide +kernel
theorem leaf26_2 :
    (extremalMasks literal6 10 25 7 ⟨10,8358539569891643392,2348844171,5⟩
      (excludeSite literal6 10 root26.2)).all list26.contains = true := by
  decide +kernel
theorem leaf26_3 :
    (extremalMasks literal6 10 25 7 ⟨58,8358539569891643392,288230378500554891,6⟩
      (excludeSite literal6 58 root26.2)).all list26.contains = true := by
  decide +kernel
theorem cover26 :
    (extremalMasks literal6 10 25 8 root26.1 root26.2).all list26.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root26.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf26_0
  · exact leaf26_1
  · exact leaf26_2
  · exact leaf26_3
#print axioms cover26
end C3Rank10
