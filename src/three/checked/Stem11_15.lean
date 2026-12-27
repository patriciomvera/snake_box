import Split11
namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def list15 : List Nat := []
open SnakeForestSearch
theorem leaf15_0 :
    (extremalMasks literal6 11 25 6 ⟨24,15996609354410492928,587243659,5⟩
      (excludeSite literal6 24 root15.2)).all list15.contains = true := by
  decide +kernel
theorem leaf15_1 :
    (extremalMasks literal6 11 25 6 ⟨27,15996609354410492928,704684171,5⟩
      (excludeSite literal6 27 root15.2)).all list15.contains = true := by
  decide +kernel
theorem leaf15_2 :
    (extremalMasks literal6 11 25 6 ⟨57,15996609354410492928,144115188646322315,6⟩
      (excludeSite literal6 57 root15.2)).all list15.contains = true := by
  decide +kernel
theorem cover15 :
    (extremalMasks literal6 11 25 7 root15.1 root15.2).all list15.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf15_0
  · exact leaf15_1
  · exact leaf15_2
#print axioms cover15
end C3Rank11
