import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root044 : State × Nat := (⟨21,12677561706298482688,1345339595,5⟩,12668554507043741696)
def list044 : List Nat := []
theorem cover044 : (collect 15 root044.1 root044.2).all list044.contains = true := by
  decide +kernel
#print axioms cover044
def root045 : State × Nat := (⟨52,12677561706298482688,4503600970612939,6⟩,12650258564838072320)
def list045 : List Nat := []
theorem cover045 : (collect 15 root045.1 root045.2).all list045.contains = true := by
  decide +kernel
#print axioms cover045
def root046 : State × Nat := (⟨61,10299643510862913536,3458764515162734795,6⟩,923113902305452032)
def list046 : List Nat := []
theorem cover046 : (collect 15 root046.1 root046.2).all list046.contains = true := by
  decide +kernel
#print axioms cover046
def root047 : State × Nat := (⟨56,10299643510862913536,1224979099986968779,6⟩,9867015372147007488)
def list047 : List Nat := []
theorem cover047 : (collect 15 root047.1 root047.2).all list047.contains = true := by
  decide +kernel
#print axioms cover047
end C24
