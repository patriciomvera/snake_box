import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root27 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def list27 : List Nat := []
open SnakeForestSearch
theorem leaf27_0 :
    (extremalMasks literal6 10 25 7 ⟨24,8502654757967762432,2332065931,5⟩
      (excludeSite literal6 24 root27.2)).all list27.contains = true := by
  decide +kernel
theorem leaf27_1 :
    (extremalMasks literal6 10 25 7 ⟨57,8502654757967762432,144115190391144587,6⟩
      (excludeSite literal6 57 root27.2)).all list27.contains = true := by
  decide +kernel
theorem cover27 :
    (extremalMasks literal6 10 25 8 root27.1 root27.2).all list27.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root27.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf27_0
  · exact leaf27_1
#print axioms cover27
end C3Rank10
