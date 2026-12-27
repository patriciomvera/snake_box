import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root17 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def list17 : List Nat := []
open SnakeForestSearch
theorem leaf17_0 :
    (extremalMasks literal6 12 25 5 ⟨24,3458623175072678912,3506471051,5⟩
      (excludeSite literal6 24 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_1 :
    (extremalMasks literal6 12 25 5 ⟨20,3458623175072678912,3490742411,5⟩
      (excludeSite literal6 20 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_2 :
    (extremalMasks literal6 12 25 5 ⟨12,3458623175072678912,3489697931,5⟩
      (excludeSite literal6 12 root17.2)).all list17.contains = true := by
  decide +kernel
theorem leaf17_3 :
    (extremalMasks literal6 12 25 5 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (excludeSite literal6 60 root17.2)).all list17.contains = true := by
  decide +kernel
theorem cover17 :
    (extremalMasks literal6 12 25 6 root17.1 root17.2).all list17.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root17.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf17_0
  · exact leaf17_1
  · exact leaf17_2
  · exact leaf17_3
#print axioms cover17
end C3Rank12
