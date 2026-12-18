import Extra452
namespace C24Bank.F073
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,3110790198413500416,4630826317917470923,6⟩,3108256906442973184)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F073
