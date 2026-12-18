import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root30 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def list30 : List Nat := []
open SnakeForestSearch
theorem leaf30_0 :
    (extremalMasks literal6 10 25 7 ⟨60,387133045191480320,12682136552822833291,6⟩
      (excludeSite literal6 60 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_1 :
    (extremalMasks literal6 10 25 7 ⟨57,387133045191480320,11673330236291842187,6⟩
      (excludeSite literal6 57 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_2 :
    (extremalMasks literal6 10 25 7 ⟨53,387133045191480320,11538222247470727307,6⟩
      (excludeSite literal6 53 root30.2)).all list30.contains = true := by
  decide +kernel
theorem leaf30_3 :
    (extremalMasks literal6 10 25 7 ⟨45,387133045191480320,11529250232588075147,6⟩
      (excludeSite literal6 45 root30.2)).all list30.contains = true := by
  decide +kernel
theorem cover30 :
    (extremalMasks literal6 10 25 8 root30.1 root30.2).all list30.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root30.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf30_0
  · exact leaf30_1
  · exact leaf30_2
  · exact leaf30_3
#print axioms cover30
end C3Rank10
