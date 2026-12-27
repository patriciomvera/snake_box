import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root26 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def list26 : List Nat := []
open SnakeForestSearch
theorem leaf26_0 :
    (extremalMasks literal6 12 25 5 ⟨24,8502654757967762432,2332065931,5⟩
      (excludeSite literal6 24 root26.2)).all list26.contains = true := by
  decide +kernel
theorem leaf26_1 :
    (extremalMasks literal6 12 25 5 ⟨57,8502654757967762432,144115190391144587,6⟩
      (excludeSite literal6 57 root26.2)).all list26.contains = true := by
  decide +kernel
theorem cover26 :
    (extremalMasks literal6 12 25 6 root26.1 root26.2).all list26.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root26.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf26_0
  · exact leaf26_1
#print axioms cover26
end C3Rank12
