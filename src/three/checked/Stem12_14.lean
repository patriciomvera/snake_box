import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root14 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def list14 : List Nat := []
open SnakeForestSearch
theorem leaf14_0 :
    (extremalMasks literal6 12 25 5 ⟨24,15996609354410492928,587243659,5⟩
      (excludeSite literal6 24 root14.2)).all list14.contains = true := by
  decide +kernel
theorem leaf14_1 :
    (extremalMasks literal6 12 25 5 ⟨27,15996609354410492928,704684171,5⟩
      (excludeSite literal6 27 root14.2)).all list14.contains = true := by
  decide +kernel
theorem leaf14_2 :
    (extremalMasks literal6 12 25 5 ⟨57,15996609354410492928,144115188646322315,6⟩
      (excludeSite literal6 57 root14.2)).all list14.contains = true := by
  decide +kernel
theorem cover14 :
    (extremalMasks literal6 12 25 6 root14.1 root14.2).all list14.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root14.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf14_0
  · exact leaf14_1
  · exact leaf14_2
#print axioms cover14
end C3Rank12
