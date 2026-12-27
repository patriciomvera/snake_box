import Extra452
namespace C24Bank.F072
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,3110790198413500416,4634204017637998795,6⟩,3101501455461523456)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F072
