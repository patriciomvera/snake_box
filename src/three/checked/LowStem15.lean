import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def list15 : List Nat := [9841873047476281483, 14498858806388499595, 14498295993874031755, 14494285045248074891, 14498788507436491915, 5277175757906420875, 6459300360183129227, 6423834513117586571, 5306730682117301387]
open SnakeForestSearch
theorem leaf15_0 :
    (collect 17 ⟨24,15996609354410492928,587243659,5⟩
      (excludeSite literal6 24 root15.2)).all list15.contains = true := by
  decide +kernel
theorem leaf15_1 :
    (collect 17 ⟨27,15996609354410492928,704684171,5⟩
      (excludeSite literal6 27 root15.2)).all list15.contains = true := by
  decide +kernel
theorem leaf15_2 :
    (collect 17 ⟨57,15996609354410492928,144115188646322315,6⟩
      (excludeSite literal6 57 root15.2)).all list15.contains = true := by
  decide +kernel
theorem cover15 :
    (collect 18 root15.1 root15.2).all list15.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf15_0
  · exact leaf15_1
  · exact leaf15_2
#print axioms cover15
end C3Low
