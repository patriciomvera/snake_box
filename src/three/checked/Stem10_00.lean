import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def list00 : List Nat := []
open SnakeForestSearch
theorem leaf00_0 :
    (extremalMasks literal6 10 25 7 ⟨29,18446620054636462080,536899787,5⟩
      (excludeSite literal6 29 root00.2)).all list00.contains = true := by
  decide +kernel
theorem cover00 :
    (extremalMasks literal6 10 25 8 root00.1 root00.2).all list00.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root00.1 = [⟨29,18446620054636462080,536899787,5⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact leaf00_0
#print axioms cover00
end C3Rank10
