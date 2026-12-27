import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root29 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def list29 : List Nat := []
open SnakeForestSearch
theorem leaf29_0 :
    (extremalMasks literal6 12 25 5 ⟨60,387133045191480320,12682136552822833291,6⟩
      (excludeSite literal6 60 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_1 :
    (extremalMasks literal6 12 25 5 ⟨57,387133045191480320,11673330236291842187,6⟩
      (excludeSite literal6 57 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_2 :
    (extremalMasks literal6 12 25 5 ⟨53,387133045191480320,11538222247470727307,6⟩
      (excludeSite literal6 53 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_3 :
    (extremalMasks literal6 12 25 5 ⟨45,387133045191480320,11529250232588075147,6⟩
      (excludeSite literal6 45 root29.2)).all list29.contains = true := by
  decide +kernel
theorem cover29 :
    (extremalMasks literal6 12 25 6 root29.1 root29.2).all list29.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root29.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf29_0
  · exact leaf29_1
  · exact leaf29_2
  · exact leaf29_3
#print axioms cover29
end C3Rank12
