import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def list02 : List Nat := [14079546784190842059, 14081798566824658123]
open SnakeForestSearch
theorem leaf02_0 :
    (collect 17 ⟨27,18158438057583321088,201344203,5⟩
      (excludeSite literal6 27 root02.2)).all list02.contains = true := by
  decide +kernel
theorem leaf02_1 :
    (collect 17 ⟨24,18158438057583321088,83903691,5⟩
      (excludeSite literal6 24 root02.2)).all list02.contains = true := by
  decide +kernel
theorem leaf02_2 :
    (collect 17 ⟨18,18158438057583321088,67388619,5⟩
      (excludeSite literal6 18 root02.2)).all list02.contains = true := by
  decide +kernel
theorem leaf02_3 :
    (collect 17 ⟨58,18158438057583321088,288230376218838219,6⟩
      (excludeSite literal6 58 root02.2)).all list02.contains = true := by
  decide +kernel
theorem cover02 :
    (collect 18 root02.1 root02.2).all list02.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root02.1 = [⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf02_0
  · exact leaf02_1
  · exact leaf02_2
  · exact leaf02_3
#print axioms cover02
end C3Low
