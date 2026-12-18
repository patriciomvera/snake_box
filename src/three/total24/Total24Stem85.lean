import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root340 : State × Nat := (⟨38,1658308949506790400,9277415509408645259,6⟩,1658238494863266816)
def list340 : List Nat := [10503289817015813259]
theorem cover340 : (collect 15 root340.1 root340.2).all list340.contains = true := by
  decide +kernel
#print axioms cover340
def root341 : State × Nat := (⟨22,1658308949506790400,9277415234534932619,6⟩,1658308949505479680)
def list341 : List Nat := []
theorem cover341 : (collect 15 root341.1 root341.2).all list341.contains = true := by
  decide +kernel
#print axioms cover341
def root342 : State × Nat := (⟨52,1658872036901262336,9272911634903367819,6⟩,505668988597179392)
def list342 : List Nat := []
theorem cover342 : (collect 15 root342.1 root342.2).all list342.contains = true := by
  decide +kernel
#print axioms cover342
def root343 : State × Nat := (⟨49,1658872036901262336,9268970985229418635,6⟩,1514475373848695808)
def list343 : List Nat := [9270446873755550859]
theorem cover343 : (collect 15 root343.1 root343.2).all list343.contains = true := by
  decide +kernel
#print axioms cover343
end C24
