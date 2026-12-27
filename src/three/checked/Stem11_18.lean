import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root18 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def list18 : List Nat := []
open SnakeForestSearch
theorem leaf18_0 :
    (extremalMasks literal6 11 25 6 ⟨24,3458623175072678912,3506471051,5⟩
      (excludeSite literal6 24 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_1 :
    (extremalMasks literal6 11 25 6 ⟨20,3458623175072678912,3490742411,5⟩
      (excludeSite literal6 20 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_2 :
    (extremalMasks literal6 11 25 6 ⟨12,3458623175072678912,3489697931,5⟩
      (excludeSite literal6 12 root18.2)).all list18.contains = true := by
  decide +kernel
theorem leaf18_3 :
    (extremalMasks literal6 11 25 6 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (excludeSite literal6 60 root18.2)).all list18.contains = true := by
  decide +kernel
theorem cover18 :
    (extremalMasks literal6 11 25 7 root18.1 root18.2).all list18.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root18.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf18_0
  · exact leaf18_1
  · exact leaf18_2
  · exact leaf18_3
#print axioms cover18
end C3Rank11
